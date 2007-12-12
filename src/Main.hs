module Main

where 

import Form
import Hylotab
import Data.Dynamic
import Data.Unique

import Data.Version        ( showVersion )
import Paths_hylotab ( version )

import System.IO           ( hPrint, stderr, hSetBuffering, stdin, BufferMode(LineBuffering)) 
import System.Exit         ( exitWith, ExitCode(ExitFailure) )

import System.Console.GetOpt ( OptDescr(..), ArgDescr(..), ArgOrder(..),
                               getOpt, usageInfo )
import System.Directory      ( getHomeDirectory, doesFileExist )
import System.FilePath       ( (</>) )
import System.Environment    ( getArgs, getProgName )
import System.FilePath(FilePath)
import System.CPUTime( getCPUTime )

import Control.Monad.Error (MonadError(..))
import Control.Applicative ( (<$>) )
import Prelude hiding ( catch, log )
import Control.Exception
import Control.Concurrent
import Control.Monad(unless)

data TimeOut = TimeOut Unique

timeOutTc :: TyCon
timeOutTc = mkTyCon "TimeOut"

instance Typeable TimeOut where
  typeOf _ = mkTyConApp timeOutTc []

timeout :: Integer -> IO a -> IO a -> IO a
timeout secs action on_timeout =
    let {
         timeout_thread seconds parent i =
         do {
             threadDelay ((fromInteger seconds) * 1000000);
             throwTo parent (DynException (toDyn (TimeOut i)))
            }
        } in
   do {
       parent  <- myThreadId;
       i       <- newUnique;
       block (do
          timeoutThreadId <- forkIO (timeout_thread secs parent i);
          catchDyn
            ( unblock (
                do {
                   result <- action;
                   killThread timeoutThreadId;
                   return result;
                   }
              )
            )
            ( \exception ->
                case exception of
                    TimeOut u | u == i -> unblock on_timeout
                    _     -> do {
                                killThread timeoutThreadId;
                                throwDyn exception
                                }
            )
         )
	}


{- Command line parameters handling -}

data Params = Params { expandmode :: Mode,
                       maxtimeout :: Integer,
                         showhelp :: Bool,
                        quietmode :: Bool,
                       frameconds :: [Form],
                         topomode :: TopoMode,
                         filename :: Maybe FilePath,
                              log :: Bool}

defaultParams :: Params
defaultParams = Params { expandmode = Extend,
                         maxtimeout = 0,
                           showhelp = False,
                         frameconds = [],
                           topomode = NoTopo ,
                           filename = Nothing,
                          quietmode = False,
                                log = False }

type ParamsModifier   = Params -> Either ParsingErrMsg Params
type ParsingErrMsg = String

parseCmds :: [String] -> Params -> Either ParsingErrMsg Params
parseCmds argv par = case getOpt RequireOrder options argv of
                       (clpMods, [],  []) -> thread clpMods par
                       (      _,unk,  []) -> fail $ "Unknown option: " ++
                                                   unwords unk
                       (     _,   _,errs) -> fail $ unlines errs


thread :: Monad m => [a -> m a] -> a -> m a
thread = foldr (\f g -> \a -> f a >>= g) return

options :: [OptDescr ParamsModifier]
options =
  [Option ['h','?']
          ["help"]
          (NoArg $ \p -> return p{showhelp = True})
          "display this help and exit",
   Option ['f']
          ["input-file"]
          (ReqArg ((not . null) ?-> \s p -> return p{filename = Just s}) "file")
          "obtain input formulas from file instead of stdin",
   Option ['t']
          ["timeout"]
          (ReqArg ((not . null) ?-> \s p -> return p{maxtimeout = read s}) "T")
          "run for at most T seconds",
   Option ['q']
          ["quiet", "silent"]
          (NoArg $ \p -> return p{quietmode = True})
          "suppress all normal output",
   Option []
          ["min"]
          (NoArg $ \p -> return p{expandmode = Try})
          "search minimal model",
   Option ['l']
          ["log"]
          (NoArg $ \p -> return p{log = True})
          "log tableau calculus"
  ] ++  
  map genAxiomOptions
             [(["trans","k4"], trans, "transitivity (k4) axiom"),
              (["intrans"], intrans, "intransitivity axiom"),
              (["refl","kt"],refl, "reflexivity axiom"),
              (["irrefl"], irrefl, "irreflexivity axiom"),
              (["symm","kb"], symm, "symmetry axiom"),
              (["asymm"], asymm,  "asymmetry axiom"),
              (["s4","kt4"], s4, "s4 axiom"),
              (["s5"], s5, "s5 axiom"),
              (["serial","kd"], serial, "serial (kd) axiom"),
              (["euclid","k5"], euclid, "euclid (k5) axiom"),
              (["kdb"], kdb, "kdb axiom"),
              (["kd4"], kd4, "kd4 axiom"),
              (["kd5"], kd5, "kd5 axiom"),
              (["k45"], k45, "k45 axiom"),
              (["kd45"], kd45, "kd45 axiom"),
              (["kb4"], kb4, "kb4 axiom"),
              (["ktb"], ktb, "ktb axiom"),
              (["antisymm"], antisymm, "antisymmetry axiom")]
   ++
  map genTopoOptions [(["t0"], TopoT0, "t0 topological axiom"),
                      (["t1"], TopoT1, "t1 topological axiom")]


genAxiomOptions :: ([String],Form,String) -> OptDescr ParamsModifier
genAxiomOptions (flags, form, description)
  = Option []
           flags
           (NoArg $ \p -> return p{frameconds = form:(frameconds p)})
           description

genTopoOptions :: ([String],TopoMode, String) -> OptDescr ParamsModifier
genTopoOptions (flags, tmode, description)
  = Option []
           flags
           (NoArg $ \p -> return p{topomode = tmode,
                                   frameconds = (s4:(frameconds p))})
           description


(?->) :: (String -> Bool) -> (String -> ParamsModifier) -> String -> ParamsModifier
p ?-> m = \s -> if (not $ null s) && p s
                  then m s
                  else \_ -> throwError ("Invalid argument: '" ++ s ++ "'")

getParams :: IO (Either ParsingErrMsg Params)
getParams =
    do let clp_0 = defaultParams
       m_rcfile <- findRc
       parse_clp_1 <- case m_rcfile of
                        Nothing -> return $ return clp_0
                        Just f  -> do rc_args <- words <$> readFile f
                                      return $  parseCmds rc_args clp_0
                                              `catchError`
                                                (\e -> fail $ f ++ ":\n" ++ e)
       --
       cmdline_args   <- getArgs
       --
       return $ do clp_1 <- parse_clp_1
                   parseCmds cmdline_args clp_1


rcfile :: FilePath
rcfile = ".hylotabrc"


findRc :: IO (Maybe FilePath)
findRc =
    do existsInCurrent <- doesFileExist rcfile
       if existsInCurrent
         then return (Just rcfile)
         else do
             home <- getHomeDirectory
             let inHome = home </> rcfile
             --
             existsInHome <- doesFileExist inHome
             if existsInHome then return (Just inHome) else return Nothing



usage :: String -> String
usage hdr = unlines [
    usageInfo hdr options,
    "",
    "If a file called `" ++  "." </> rcfile ++ "' or `" ++ "~" </> rcfile
    ++ "' exists, it will be scanned for arguments first"
    ]


showInfo :: IO ()
showInfo = putStrLn ("HyLoTab " ++ showVersion version ++ ": no input file.\n" ++
		     "Usage: `--help' option gives basic information.\n")


main :: IO ()
main = do r <- runCmdLineVersion
                `catch` \e -> do
                    hPrint stderr (show e)
                    exit r_RUNTIME_ERROR
          --
          case r of
            Nothing        -> exit r_DID_NOT_RUN
            Just (SAT _)   -> exit r_SAT
            Just UNSAT     -> exit r_UNSAT
            Just TIMEOUT   -> exit r_TIMEOUT
    --
    where r_SAT           = 1
          r_UNSAT         = 2
          r_TIMEOUT       = 3
          r_DID_NOT_RUN   = 10
          r_RUNTIME_ERROR = 13

exit :: Int -> IO a
exit = exitWith . ExitFailure

runCmdLineVersion :: IO (Maybe SatFlag)
runCmdLineVersion =
    do p_clp <- getParams
       case p_clp of
         Left  err -> do putStrLn header
                         putStrLn err
                         progName <- getProgName
                         putStrLn $ "Try `" ++ progName ++ " --help' " ++
                                     "for more information"
                         return Nothing
         --
         Right clp -> if showhelp clp
                        then do putStrLn header
                                progName <- getProgName
                                putStrLn $ usage (progName ++ " [OPTIONS]")
                                putStrLn gpl_tag
                                return Nothing
                        --
                        else Just <$> runWithParams clp

runWithParams :: Params -> IO (SatFlag)
runWithParams par =
 do  start <- getCPUTime
     --
     let myPutStrLn = if quietmode par then const (return ()) else putStrLn
     --
     let fromStdIn = do myPutStrLn $ "Reading from stdin (run again with" ++
                                     "`--help' for usage options)"
                        hSetBuffering stdin LineBuffering
                        getContents

     f <- str2form <$> maybe fromStdIn readFile (filename par)
     --
     let f2 = case topomode par of
               TopoT0 -> convertT0 f
               TopoT1 -> convertT1 f            
               NoTopo -> f
     --
     f `seq` myPutStrLn $ "\nInput:\n{ " ++ (show f2) ++" }\nEnd of input\n"
     --
     let fcs = frameconds par
     let md = expandmode par
     let verbose = log par
     --
     unless (null fcs) $ myPutStrLn $ "\nAxioms:\n{ " ++ show fcs ++ " }\n"
     --
     result <- if (not ((maxtimeout par) == 0))
                then timeout (maxtimeout par)
                             (genSat verbose md fcs f2)
                             (return TIMEOUT)
                else (genSat verbose md fcs f2)
     --
     case result of
        SAT nodes   ->  myPutStrLn $ "satisfiable:\n" ++ extract (head nodes)
        UNSAT       ->  myPutStrLn "not satisfiable"
        TIMEOUT     ->  myPutStrLn "TIMEOUT"
     -- 
     end <- getCPUTime
     let elapsedTime = fromInteger (end - start) / 1000000000000.0
     myPutStrLn $ "Elapsed time: " ++ show (elapsedTime :: Double)
     --
     return result


header :: String
header = unlines ["Hylotab" ++ showVersion version,
                  "J. van Eijck, G. Hoffmann. (c) 2002-2007."]

gpl_tag :: String
gpl_tag = unlines [
    "This program is distributed in the hope that it will be useful,",
    "but WITHOUT ANY WARRANTY; without even the implied warranty of",
    "MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the",
    "GNU General Public License for more details."]

