module Main

where 

import Form
import Hylotab
import System
import Control.Exception
import Control.Concurrent
import Data.Dynamic
import Data.Unique
import Char(isDigit)
import Data.Version        ( showVersion )
import Paths_hylotab ( version )

data TimeOut = TimeOut Unique

timeOutTc :: TyCon
timeOutTc = mkTyCon "TimeOut"

instance Typeable TimeOut where
  typeOf _ = mkTyConApp timeOutTc []

timeout :: Integer -> IO () -> IO () -> IO ()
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

showInfo :: IO ()
showInfo = putStrLn ("HyLoTab " ++ showVersion version ++ ": no input file.\n" ++
		     "Usage: `--help' option gives basic information.\n")

showHelp :: IO ()
showHelp = putStrLn ("Usage: \n" ++
 "  hylotab [SATOPTION] [FRAMEOPTION] [-t TIMEOUT]... FILE\n\n" ++
 "  -t TIMEOUT : timeout in seconds. Default : none\n" ++
 "  satoption   : --help (print this help information)\n" ++
 "                --min  (search for minimal models)\n" ++
 "  frameoptions: -trans -k4 -intrans -refl -kt -irrefl -symm\n" ++
 "                -kb -asymm -s4 -kt4 -s5 -serial -kd -euclid\n" ++
 "                -k5 -kdb -kd4 -kd5 -k45 -kd45 -kb4 -ktb -antisymm\n" ++
 "  topological axioms: -t0 -t1\n\n" ++
 "  Examples of use:\n\n" ++
 "  hylotab -s4 form1           (satisfy form1 in s4 model)\n" ++
 "  hylotab -refl -trans form1  (idem) \n" ++
 "  hylotab --min -kt form1     (satisfy form1 in minimal refl model)\n" ++
 "  hylotab --min -refl form1   (idem)\n\n")

frameOptions :: [String] 
frameOptions = ["-trans", "-k4", "-intrans", "-refl", "-kt", "-irrefl", 
                "-symm", "-kb", "-asymm", "-s4", "-kt4", "-s5", 
                "-serial", "-kd", "-euclid", "-k5", "-kdb", "-kd4", 
                "-kd5", "-k45", "-kd45", "-kb4", "-ktb", "-antisymm"]

topoOptions :: [String] 
topoOptions = ["-t0","-t1"]


option2form :: String -> Form 
option2form "-trans"    = trans
option2form "-k4"       = k4 
option2form "-intrans"  = intrans 
option2form "-refl"     = refl
option2form "-kt"       = kt
option2form "-irrefl"   = irrefl
option2form "-symm"     = symm
option2form "-kb"       = kb
option2form "-asymm"    = asymm
option2form "-s4"       = s4
option2form "-kt4"      = kt4
option2form "-s5"       = s5
option2form "-serial"   = serial
option2form "-kd"       = kd
option2form "-euclid"   = euclid
option2form "-k5"       = k5
option2form "-kdb"      = kdb
option2form "-kd4"      = kd4
option2form "-kd5"      = kd5
option2form "-k45"      = k45
option2form "-kd45"     = kd45
option2form "-kb4"      = kb4
option2form "-ktb"      = ktb
option2form "-antisymm" = antisymm
option2form _           = error "option2form"

option2TopoMd :: String -> TopoMode
option2TopoMd "-t0" = TopoT0
option2TopoMd "-t1" = TopoT1
option2TopoMd _     = error "option2TopoMd"

parseArgs :: [String] -> [(Mode,TopoMode,Integer,[Form],String)]
-- mode , topological mode, timeout, axiom formulas, input file
parseArgs args = parseArgs' args (Extend,NoTopo,0,[])

parseArgs' :: [String] -> (Mode,TopoMode,Integer,[Form]) -> [(Mode,TopoMode,Integer,[Form],String)]
parseArgs' [] _ = []
parseArgs' [name] (md,topoMd,t,flist) = if (head name == '-') then [] 
                                           else [(md,topoMd,t,flist,name)]


parseArgs' (arg:arg2:args) (md,topoMd,_,flist) 
  | arg == "-t" && (all isDigit arg2)      = parseArgs' args (md,topoMd,read arg2::Integer,flist)


parseArgs' (arg:args) (md,topoMd,t,flist) 
  | arg == "--help"       = []
  | arg == "--min"        = parseArgs' args (Try,topoMd,t,flist)
  | elem arg frameOptions = parseArgs' args (md,topoMd,t,((option2form arg):flist))
  | elem arg topoOptions  = parseArgs' args (md,(option2TopoMd arg),t,(s4:flist))  -- add topological mode and force S4
  | otherwise             = []


main :: IO ()
main = do { 
	   args <- getArgs;
	   if null args then showInfo
           else if parseArgs args == [] then showHelp
           else let [(md,topoMd,timeoutValue,fs,name)] = parseArgs args in 
                     do {
                          fstring <- readFile name; 
                          let { form_ = str2form fstring;  };
                          let { form = case topoMd of
                                      TopoT0 -> convertT0 form_
                                      TopoT1 -> convertT1 form_
                                      NoTopo -> form_ };
                          putStr ("Formula: " ++ show form ++ "\n");


                          if (not (timeoutValue == 0))
                           then timeout timeoutValue
                                        (genSat md fs form)
                                        (putStr "Timeout reached.\n")
                           else (genSat md fs form)
                        }
          }

