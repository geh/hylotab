module Form
(
Form(..),  PropSymbol(..),
NomSymbol(..),
RelSymbol(..), inv,
StateVar(..),
Id, Rel, Nom(..),
flattenConj , flattenDisj, fuseLists, disjList, nnf, nnfs, compress, nf,
defaultRel,
parse
)

where

import Data.List

import HyLo.Signature.Simple( PropSymbol(..),
                              NomSymbol(..),
                              RelSymbol(..), inv,
                              StateVar(..))

import qualified HyLo.InputFile as InputFile
import qualified HyLo.Formula as F


type Id   = Int
type Rel  = Int

defaultRel :: RelSymbol
defaultRel = RelSymbol 1

-- Nominals can be constants, new parameters (constant nominals added
-- during the tableau development process), or variables.
data Nom =   C NomSymbol
           | N NomSymbol
           | V StateVar
           deriving (Eq,Ord)

instance Show Nom where 
   show (C n) = show n
   show (V n) = show n
   show (N n) = show n ++ "_"

data Form =  Bool Bool
           | Prop PropSymbol
           | Nom  Nom
           | Neg  Form
           | Conj [Form]
           | Disj [Form]
           | Impl Form Form
           | A    Form
           | E    Form
           | Box  RelSymbol Form
           | Dia  RelSymbol Form
           | At   Nom Form
           | Down StateVar Form
     deriving (Eq,Ord)

instance Show Form where 
   show (Bool True)         = "T"
   show (Bool False)        = "F"
   show (Prop i)            = show i
   show (Nom i)             = show i
   show (Neg f)             = '-' : show f
   show (Conj [])           = "T" 
   show (Conj fs)           = "(" ++ (separate " & " fs) ++ ")"
   show (Disj [])           = "F" 
   show (Disj fs)           = "(" ++ (separate " v " fs) ++ ")"
   show (Impl f1 f2)        = "(" ++ show f1 ++ " -> " ++ show f2 ++ ")"
   show (A f)               = 'A' : show f
   show (E f)               = 'E' : show f
   show (Box name f)        = "[" ++ show name ++ "]" ++ show f
   show (Dia name f)        = "<" ++ show name ++ ">" ++ show f
   show (At nom f)          = '@': show nom ++ show f
   show (Down i f)          = "D" ++ show i ++ "." ++ show f


parse :: String -> Form
parse = convert . InputFile.parse

convert :: [F.Formula NomSymbol PropSymbol RelSymbol StateVar] -> Form
convert fs = conv_ $ foldr (\f1 f2 -> f1 F.:&: f2) F.Top fs

conv_ :: F.Formula NomSymbol PropSymbol RelSymbol StateVar -> Form
conv_ F.Top = Bool True
conv_ F.Bot = Bool False
conv_ (F.Prop p) = Prop p
conv_ (F.Nom n) = Nom (C n)
conv_ (F.SVar v) = Nom (V v)
conv_ (F.Neg f) = Neg $ conv_ f
conv_ (f1 F.:&: f2) = Conj $ flattenConj [(conv_ f1),(conv_ f2)]
conv_ (f1 F.:|: f2) = Disj $ flattenDisj [(conv_ f1),(conv_ f2)]
conv_ (f1 F.:-->: f2) = Impl (conv_ f1) (conv_ f2)
conv_ (f1 F.:<-->: f2) = Conj [Impl cf1 cf2, Impl cf2 cf1] where cf1 = conv_ f1 ; cf2 = conv_ f2
conv_ (F.Diam r f) = Dia r (conv_ f)
conv_ (F.Box r f) = Box r (conv_ f)
conv_ (F.At n f) = At (C n) (conv_ f)
conv_ (F.Atv v f) = At (V v) (conv_ f)
conv_ (F.A f) = A (conv_ f)
conv_ (F.E f) = E (conv_ f)
conv_ (F.D _) = error "not implemented"
conv_ (F.B _) = error "not implemented"
conv_ (F.Down v f) = Down v (conv_ f)


flattenConj :: [Form] -> [Form]
flattenConj []                = []
flattenConj ((Conj conjs):fs) = flattenConj conjs ++ flattenConj fs
flattenConj ( f          :fs) = f : (flattenConj fs)


flattenDisj :: [Form] -> [Form]
flattenDisj []                = []
flattenDisj ((Disj disjs):fs) = flattenDisj disjs ++ flattenDisj fs
flattenDisj ( f          :fs) = f : (flattenDisj fs)

{- Normal Forms -}

-- Function fuseLists will be used to keep the components of 
-- a formula ordered. 

fuseLists :: Ord a => [a] -> [a] -> [a]
fuseLists [] ys = ys
fuseLists xs [] = xs
fuseLists xs@(x:xs') ys@(y:ys') =
  case compare x y of
   LT -> x:(fuseLists xs' ys)
   EQ -> x:(fuseLists xs' ys')
   GT -> y:(fuseLists xs  ys')

-- disjList maps a disjunction of formulas to an equivalent 
-- conjunction of formulas. 

disjList :: [Form] -> [Form]
disjList []   = [Bool False]
disjList [fm] = [fm]
disjList (fm_:fms_) = map (disj fm_) (disjList fms_)
  where
  disj (Disj fms) (Disj fms') = Disj (fuseLists fms fms')
  disj (Disj fms) fm          = Disj (fuseLists fms [fm])
  disj fm         (Disj fms)  = Disj (fuseLists [fm] fms)
  disj fm         fm'         = Disj [fm,fm']
  
-- Negation normal form: like negation normal form for modal logic,
-- except for the case that we also apply the following rules:
-- \[ 
-- A (\phi_1 \land \cdots \land \phi_n) \Rightarrow 
--   (A \phi_1 \land \cdots \land A \phi_n) 
-- \]
-- \[ 
-- \Ibox{i} (\phi_1 \land \cdots \land \phi_n) \Rightarrow 
--   (\Ibox{i} \phi_1 \land \cdots \land \Ibox{i} \phi_n) 
-- \]
-- \[
-- \Icbox{i} (\phi_1 \land \cdots \land \phi_n) \Rightarrow 
--   (\Icbox{i} \phi_1 \land \cdots \land \Icbox{i} \phi_n) 
-- \]
-- \[
-- \downarrow x.  (\phi_1 \land \cdots \land \phi_n) \Rightarrow 
--   (\downarrow x. \phi_1 \land \cdots \land \downarrow x. \phi_n) 
-- \]
-- \[
-- @ n (\phi_1 \land \cdots \land \phi_n) \Rightarrow 
--   (@ n \phi_1 \land \cdots \land @ n \phi_n) 
-- \]
-- \[
-- @ n (\phi_1 \lor \cdots \lor \phi_n) \Rightarrow 
--   (@ n \phi_1 \lor \cdots \lor @ n \phi_n) 
-- \]

nnf :: Form -> [Form] -- TODO Form
nnf (Bool True) = []
nnf (Neg (Bool True)) = [Bool False]
nnf (Bool False) = [Bool False]
nnf (Neg (Bool False)) = []
nnf (Nom nom) = [Nom nom]
nnf (Neg (Nom nom)) = [Neg (Nom nom)]
nnf (Prop prop) = [Prop prop]
nnf (Neg (Prop prop)) = [Neg (Prop prop)]
nnf (Conj fms) = nnfs fms 
nnf (Neg (Conj fms)) = disjList (map Neg fms)
nnf (Disj fms) = disjList fms
nnf (Neg (Disj fms)) = nnfs (map Neg fms)
nnf (Impl fm fm') = nnf (Disj [Neg fm,fm'])
nnf (Neg (Impl fm fm')) = nnf (Conj [fm,Neg fm'])
nnf (A fm) = map A (nnf fm) 
nnf (Neg (A fm)) = map E (nnf (Neg fm))
nnf (E fm) = map E (nnf fm) 
nnf (Neg (E fm)) = map A (nnf (Neg fm))
nnf (Box rel fm) = map (\x -> (Box rel x)) (nnf fm) 
nnf (Neg (Box rel fm)) = [Dia rel (Conj (nnf (Neg fm)))]
nnf (Dia rel fm) = [Dia rel (Conj (nnf fm))]
nnf (Neg (Dia rel fm)) = map (\x -> (Box rel x)) (nnf (Neg fm))
nnf (At nom (Disj fms)) = [Disj (nnfs (map (\x -> (At nom x)) fms))]
nnf (At nom fm) = map (\x -> (At nom x)) (nnf fm)
nnf (Neg (At nom fm)) = map (\x -> (At nom x)) (nnf (Neg fm))
nnf (Down v fm) = map (\x -> (Down v x)) (nnf fm)
nnf (Neg (Down v fm)) = map (\x -> (Down v x)) (nnf (Neg fm))
nnf (Neg (Neg fm)) = nnf fm

-- Put a list of formulas in negation normal form: 
nnfs :: [Form] -> [Form]
nnfs = concat . (map nnf)

-- Compress a formula by removing redundant occurrences of $A$, $E$, $@ n$. 
compress :: Form -> Form 
compress (At _ (At n fm)) = compress (At n fm)
compress (At k fm) = At k (compress fm) 
compress (A (A fm)) = compress (A fm)
compress (A (E fm)) = compress (E fm)
compress (E (E fm)) = compress (E fm)
compress (E (A fm)) = compress (A fm)
compress (A fm)     = A (compress fm) 
compress (E fm)     = E (compress fm) 
compress (Neg fm)   = Neg (compress fm)
compress (Box rel fm) = Box rel (compress fm)
compress (Dia rel fm) = Dia rel (compress fm) 
compress (Down v fm) = Down v (compress fm) 
compress fm          = fm

nf :: Form -> [Form]
nf fm = map compress (nnf fm)

separate :: Show a => String -> [a] -> String
separate _ [] = ""
separate s os = foldl1 (\a1 a2 -> (a1 ++ s ++ a2)) $ map show os
