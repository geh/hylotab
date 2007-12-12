module Hylotab where 
import List 
import Form
import qualified Parser as P
import qualified HyLo.InputFile.Lexer as L


type Index    = Int
type Domain   = [Nom]

add :: (Eq a) => a -> [a] -> [a]
add x xs = if elem x xs then xs else (x:xs)


-- collect the constant nominals and the free occurrences of
-- variable nominals from a formula or a formula list. 
nomsInForm :: Form -> [Nom]
nomsInForm (Bool _)       = []
nomsInForm (Prop _)       = []
nomsInForm (Nom nom)      = [nom]
nomsInForm (Neg f)        = nomsInForm f
nomsInForm (Conj fs)      = nomsInForms fs
nomsInForm (Disj fs)      = nomsInForms fs
nomsInForm (Impl f1 f2)   = nomsInForms [f1,f2]
nomsInForm (A f)          = nomsInForm f
nomsInForm (E f)          = nomsInForm f
nomsInForm (Box _ f)      = nomsInForm f
nomsInForm (Dia _ f)      = nomsInForm f
nomsInForm (At nom f)     = add nom (nomsInForm f)
nomsInForm (Down x f)     = filter (/= (V x)) (nomsInForm f)

nomsInForms :: [Form] -> [Nom]
nomsInForms = nub . concat. map nomsInForm 

type Subst = (Nom,Nom)

-- Application of a substitution to a nominal:
appNom :: Subst -> Nom -> Nom 
appNom (n,m) nom = if n == nom then m else nom 

-- Application of a substitution to a domain. Note that the substitution
-- may identify individuals, so after the substitutition we have to clean
-- up the list with nub to remove possible duplicates.
appDomain :: Subst -> Domain -> Domain
appDomain = map . appNom

-- Application of a substitution to a list of (Nom,Nom) pairs:
appNNs :: Subst -> [(Nom,Nom)] -> [(Nom,Nom)]
appNNs b = map (\ (n,m) -> (appNom b n, appNom b m))

-- Application of a substitution to a list of (Nom,Rel,Nom) triples: 
appNRNs :: Subst -> [(Nom,Rel,Nom)] -> [(Nom,Rel,Nom)]
appNRNs b = map (\ (n,r,m) -> (appNom b n, r, appNom b m))

-- Application of a substitution to a list of (Nom,PropName) pairs: 
appNPs :: Subst -> [(Nom,PropSymbol)] -> [(Nom,PropSymbol)]
appNPs b = map (\ (n,name) -> (appNom b n, name))

-- Application of a substitution to a formula or a formula list.  
-- Note that substitutions only affect the _free_ 
-- variables of a formula

appF :: Subst -> Form -> Form 
appF _ (Bool tv)       = (Bool tv)
appF _ (Prop p)        = (Prop p) 
appF b (Nom nom)       = (Nom (appNom b nom))
appF b (Neg f)         = Neg (appF b f)
appF b (Conj fs)       = Conj (appFs b fs)
appF b (Disj fs)       = Disj (appFs b fs)
appF b (Impl f1 f2)    = Impl (appF b f1) (appF b f2)
appF b (A f)           = A (appF b f)
appF b (E f)           = E (appF b f)
appF b (Box r f)       = Box r (appF b f)
appF b (Dia r f)       = Dia r (appF b f)
appF b (At n f)        = At (appNom b n) (appF b f)
appF (C n,nom) (Down m f) = Down m (appF (C n,nom) f) 
appF (N n,nom) (Down m f) = Down m (appF (N n,nom) f) 
appF (V n,nom) (Down m f) | n == m    = Down m f
                          | otherwise = Down m (appF (V n,nom) f) 

appFs :: Subst -> [Form] -> [Form]
appFs = map . appF 

-- Application of a substitution to a list of (Nom,Rel,Form) triples: 
appNRFs :: Subst -> [(Nom,Rel,Form)] -> [(Nom,Rel,Form)]
appNRFs b = map (\ (n,r,f) -> (appNom b n, r, appF b f))


{- Tableau Nodes and Tableaux -}

                                               -- A node of a tableau consists of 
data Node = Nd {   idx :: Index,               -- a tableau index (needed to generate fresh tableau parameters),
                   dom :: Domain,              -- a domain (all nominals occurring at the node),
                  neqs :: [(Nom,Nom)],         -- a list of nominal pairs to represent the n != m
                                               --       constraints on the node,
                  accs :: [(Nom,Rel,Nom)],     -- a list of (n,i,m) triples to represent the n<Ri>m 
                                               --       accessibilities on the node 
                   ufs :: [Form],              -- a list of formulas to represent 
                                               --       the A formulas that have been applied to 
                                               --       all nominals in the domain of the node 
                                               --       (the universal constraints of the node), 
                 boxes :: [(Nom,Rel,Form)],    -- a list of (n,i,phi) triples to represent 
                                               --       the (@n [i] phi) formulas of the node that have been combined
                                               --       with all the (n<i>m) accessibilities on the node (the boxed constraints
                                               --       of the node)
                cboxes :: [(Nom,Rel,Form)],    -- a list of (n,i,phi) triples to represent 
                                               --       the (@n [-i] phi) formulas of the node that have
                                               --       been combined with all the (m<i>n) accessibilities on the node
                                               --       (the converse boxed constraints of the node),
                   pos :: [(Nom,PropSymbol)],  -- a list of (n,i) pairs to represent the 
                                               --       positive atom attributions (@ n p_i) on the node,
                   neg :: [(Nom,PropSymbol)],  -- a list of (n,i) pairs to represent the 
                                               --       negative atom attributions (@ n - p_i) on the node,
                 forms :: [Form]               -- a list of pending formulas at the node (these are the formulas 
                                               --       yet to be treated by the proof engine). 
               }
              deriving (Eq,Show)

type Tableau = [Node]

  
isAlpha, isBeta :: Form -> Bool
isAlpha (Conj _)         = True
isAlpha (Neg (Disj _))   = True
isAlpha (Neg (Impl _ _)) = True
isAlpha _                = False 
isBeta (Disj _)          = True
isBeta (Impl _ _)        = True 
isBeta (Neg (Conj _))    = True
isBeta _                 = False

isA, isE :: Form -> Bool
isA (A _)             = True
isA (Neg (E _))       = True
isA _                 = False
isE (E _)             = True
isE (Neg (A _))       = True
isE _                 = False

isBox, isDiamond :: Form -> Bool
isBox (Box _ _)             = True
isBox (Neg (Dia _ _))       = True
isBox  _                    = False
isDiamond (Dia _ _)         = True
isDiamond (Neg (Box _ _))   = True 
isDiamond  _                = False

isDown, isLabel :: Form -> Bool 
isDown (Down _ _ )       = True
isDown (Neg (Down _ _ )) = True
isDown _                 = False 
isLabel (At _ _)         = True
isLabel (Neg (At _ _))   = True
isLabel _                = False 

isBool,isPlit, isNlit :: Form -> Bool
isBool (Bool _)         = True
isBool (Neg (Bool _))   = True 
isBool _                = False 
isPlit (Prop _)         = True 
isPlit _                = False
isNlit (Neg (Prop _))   = True 
isNlit _                = False 

isNom, isNgNom, isAcc, isDneg :: Form -> Bool
isNom (Nom _)                       = True 
isNom  _                            = False 
isNgNom (Neg (Nom _))               = True 
isNgNom _                           = False 
isAcc (Dia _ (Nom _))               = True
isAcc (Neg (Box _ (Neg (Nom _))))   = True
isAcc _                             = False
isDneg (Neg (Neg _))                = True
isDneg _                            = False

isInvRel :: Form -> Bool
isInvRel (Box (RelSymbol _)  _)         = False
isInvRel (Dia (RelSymbol _)  _)         = False
isInvRel (Neg (Box (RelSymbol _)    _)) = False
isInvRel (Neg (Dia (RelSymbol _)    _)) = False
isInvRel (Box (InvRelSymbol _) _)       = True
isInvRel (Dia (InvRelSymbol _) _)       = True
isInvRel (Neg (Box (InvRelSymbol _) _)) = True
isInvRel (Neg (Dia (InvRelSymbol _) _)) = True
isInvRel f                              = error $ "error isInvRel: " ++ show f

getBool :: Form -> Bool
getBool (Bool b)       = b
getBool (Neg (Bool b)) = not b
getBool _              = error "error getBool"

-- Function for converting a literal (a propositional atom or a negation
-- of a propositional atom) at a nominal n to a pair consisting of the
-- n and the name of the atom.

nf2np :: Nom -> Form -> (Nom,PropSymbol)
nf2np nom (Prop name)       = (nom,name)
nf2np nom (Neg (Prop name)) = (nom,name)
nf2np _ _                   = error "error nf2np"

-- Function for converting a nominal m or negated nominal !m, at a 
-- nominal n, to the pair (n,m). 

nf2nn :: Nom -> Form -> (Nom,Nom)
nf2nn n (Nom m)       = (n,m)
nf2nn n (Neg (Nom m)) = (n,m) 
nf2nn _ _             = error "error nf2nn"

-- Function for getting the nominal out of a nominal formula, a negated 
-- nominal formula, or an access formula 

getNom :: Form -> Nom 
getNom (Nom nom)                      = nom
getNom (Neg (Nom nom))                = nom
getNom (Dia _ (Nom nom))              = nom
getNom (Neg (Box _ (Neg (Nom nom))))  = nom
getNom _                              = error "error getNom"

-- Function for getting the relation and the target nominal out of a 
-- box or diamond formula: 

getRel :: Form -> Rel
getRel (Dia (RelSymbol rel) _)           = rel
getRel (Dia (InvRelSymbol rel) _)        = rel
getRel (Box (RelSymbol rel) _)           = rel
getRel (Box (InvRelSymbol rel) _)        = rel
getRel (Neg (Dia (RelSymbol rel) _))     = rel
getRel (Neg (Dia (InvRelSymbol rel) _))  = rel
getRel (Neg (Box (RelSymbol rel) _))     = rel
getRel (Neg (Box (InvRelSymbol rel) _))  = rel
getRel _                  = error "error getRel"

-- The components of a (non-literal) formula are given by: 

components :: Form -> [Form]
components (Conj fs)          = fs
components (Disj fs)          = fs 
components (Impl f1 f2)       = [Neg f1,f2]
components (Neg (Conj fs))    = map Neg fs 
components (Neg (Disj fs))    = map Neg fs 
components (Neg (Impl f1 f2)) = [f1,Neg f2]
components (Neg (Neg f))      = [f]
components (A f)              = [f]
components (Neg (A f))        = [Neg f]
components (E f)              = [f]
components (Neg (E f))        = [Neg f]
components (Box _ f)          = [f]
components (Neg (Box _ f))    = [Neg f]
components (Dia _ f)          = [f]
components (Neg (Dia _ f))    = [Neg f]
components (Down _ f)         = [f]
components (Neg (Down _ f))   = [Neg f]
components (At _ f)           = [f] 
components (Neg (At _ f))     = [Neg f]
components _                  = error "error components"

-- Located components of a (non-literal) formula: 

lcomponents :: Nom -> Form -> [Form]
lcomponents nom f = [At nom f' | f' <- components f ]

-- For label formulas, the following function returns the label: 

getLabel :: Form -> Nom 
getLabel (At nom _)       = nom
getLabel (Neg (At nom _)) = nom
getLabel _                = error "error getLabel"

-- For binder formulas, the following function returns the binder: 

binder :: Form -> Id 
binder (Down (StateVar x) _)       = x
binder (Neg (Down (StateVar x) _)) = x
binder _                           = error "error binder"

-- Check a list of formulas for nominal contradiction. 

checkNom :: [Form] -> Bool
checkNom fs = null [ m | (At n (Neg (Nom m))) <- fs, m == n ]

-- Check of a list of formulas for contradiction (not used now; but could 
-- be included in the definition of check below): 

checkFs :: [Form] -> Bool
checkFs fs = all (\ (f,f') ->  (f /= (Neg f') && (Neg f) /= f')) fpairs   
  where fpairs = [ (f,f') | (At c f) <- fs, (At c' f') <- fs, c == c' ]

-- Checking a node for closure, with closure indicated by return of [] 

check :: Node -> [Node]
check node =
  if (checkNN (neqs node)) 
     && (checkPN (pos node) (neg node)) 
     && (checkNom (forms node))
--   && (checkFs (forms node))
  then [node] else []
  where checkNN           = all (\(m,n) -> m /= n)     
        checkPN poss negs = (intersect poss negs) == []

-- Sometimes we just have to check the final component of a node: 

checkNdNom :: Node -> [Node]
checkNdNom node =
  if (checkNom (forms node)) then [node] else []


{- Tableau Expansion -}

step :: Node -> Tableau

-- Applying an expansion step to a node N yields a tableau, i.e., a list 
-- of nodes. If the expansion step results in closure of N, we return 
-- []. Otherwise we return a non-empty list of open tableau nodes. 

-- If the function is called for a node N with an empty pending formula
-- list, there is nothing left to do, so we return [N].

step node | null (forms node) = check node

-- If the list of pending formulas starts with a Boolean constant, then 
-- remove it if it is the constant True, otherwise close the node: 

step node 
  | isBool f = if getBool f 
               then [node{forms=fs}]
               else []

-- The list of pending formulas starts with a propositional literal:
-- check for closure; if the node does not close, then add the literal to
-- the appropriate list.

  | isPlit f = let 
                 ni   = nf2np nom f 
                 pos' = add ni (pos node)
               in 
    if elem ni (neg node) then [] 
    else [node{forms=fs, pos=pos'}]

  | isNlit  f = let 
                 ni   = nf2np nom f  
                 neg' = add ni (neg node)
                in 
    if elem ni (pos node) then [] 
    else [node{forms=fs, neg=neg'}]

-- The list of pending formulas starts with a nominal. In this case we
-- perform a substitution and check for closure. Note the following: 

-- * Applying a substitution to a list of access relations may result
--  in a _change_ in the access relations, and thus in a violation of 
--  a universal constraint, thus destroying the invariant that the universal
--  constraints hold for all nominals present at the node. To restore 
-- that invariant, we have to take care that the universal constraints 
-- get (re-)applied to the new nominal that fuses two old ones. 

-- * Applying a
-- substitution to a list of access relations may result in new access
-- relations, thus destroying the invariant that the box and converse box
-- constraints of the node have been applied for all access relations of
-- the node. To restore that invariant, we have to take care that all box
-- and converse box constraints get applied to the new access relations.

-- * Applying a substitution to a list of box constraints may result 
-- in new box constraints, thus destroying the invariant that the box
-- constraints of the node have been applied for all access relations of
-- the node. To restore that invariant, we have to apply all new box
-- constraints to all access relations of the node.

-- * Applying a substitution to a list of converse box constraints may result 
-- in new converse box constraints, thus destroying the invariant that
-- the converse box constraints of the node have been applied for all
-- access relations of the node. To restore that invariant, we have to
-- apply all new converse box constraints to all access relations of the
-- node.

  | isNom f =
    if getNom f == nom
     then [node{forms=fs}]
     else 
          let 
            k_        = getNom f 
            m         = min k_ nom
            n         = max k_ nom
            dom'      = nub $ appDomain (n,m) (dom node)
            neqs'     = nub $ appNNs (n,m) (neqs node)
            accs'     = nub $ appNRNs (n,m) (accs node)
            ufs'      = nub $ appFs (n,m) (ufs node)
            boxes'    = nub $ appNRFs (n,m) (boxes node)
            newboxes  = boxes' \\ (boxes node)
            cboxes'   = nub $ appNRFs (n,m) (cboxes node)
            newcboxes = cboxes' \\ (cboxes node)
            pos'      = nub $ appNPs (n,m) (pos node)
            neg'      = nub $ appNPs (n,m) (neg node)
            forms'    = nub $ appFs  (n,m) (forms node)
            newaccs   = accs' \\ (accs node)
            us        = [ At m g | g <- ufs'          ]
            bs1       = [ At l g | (k,r,l)   <- newaccs, 
                                   (k',r',g) <- boxes',
                                   k == k', r == r'   ]
            bs2       = [ At l g | (k,r,l)   <- accs',
                                   (k',r',g) <- newboxes,
                                   k == k', r == r'   ]
            cs1       = [ At k g | (k,r,l)   <- newaccs, 
                                   (l',r',g) <- cboxes',
                                    l == l', r == r'   ]
            cs2       = [ At k g | (k,r,l)   <- accs', 
                                   (l',r',g) <- newcboxes,
                                    l == l', r == r'   ]
            newforms  = nub $ forms' ++ us ++ bs1 ++ bs2 ++ cs1 ++ cs2
         in
     check node{dom = dom',
                neqs = neqs',
                accs = accs',
                ufs = ufs',
                boxes = boxes',
                cboxes = cboxes',
                pos = pos',
                neg = neg',
                forms = newforms}

-- The list of pending formulas starts with a negated nominal: check for
-- closure. If the node does not close, add a new inequality (m != n)
-- to the inequality list of the node.

  | isNgNom f =
      if (getNom f) == nom
       then []
       else 
          let 
            k = getNom f
            m = min k nom
            n = max k nom
            neqs' = add (m,n) (neqs node)
          in
         [node{neqs = neqs', forms = fs}]

-- The list of pending formulas starts with an access formula

  | isAcc f && (not $ isInvRel f)
      =
          let 
            (r,n) = (getRel f, getNom f)
            accs' = add (nom,r,n) (accs node)
            dom'  = add n (dom node)
            fs'   = if elem (nom,r,n) (accs node) -- check is the access relation is already in the node
                     then fs 
                     else nub $ fs ++ us ++ bs ++ cs
            us    = [ At n g   | g <- (ufs node)         ] -- add universal constraints 
            bs    = [ At n g   | (m,s,g) <- (boxes node),
                                  m == nom, s == r       ] -- add box constaints
            cs    = [ At nom g | (m,s,g) <- (cboxes node),
                                  m == n, s == r         ] -- add inverse box constraints
          in 
    checkNdNom node{dom = dom',
                    accs = accs',
                    forms = fs'
                   }

  | isAcc f && (isInvRel f)
      =
           let 
             (r,n) = (getRel f, getNom f)
             accs' = add (n,r,nom) (accs node)
             dom'  = add n (dom node)
             fs'   = if elem (n,r,nom) (accs node)
                      then fs
                      else nub $ fs ++ us ++ bs ++ cs
             us    = [ At n g     | g <- (ufs node)          ]
             bs    = [ At nom g   | (m,s,g) <- (boxes node),
                                     m == n, s == r          ]
             cs    = [ At n g     | (m,s,g) <- (cboxes node),
                                     m == nom, s == r        ]
           in 
    checkNdNom node{dom = dom',
                    accs = accs',
                    forms = fs'
                   }

-- The list of pending formulas starts with a double negation: apply the 
-- double negation rule. 

  | isDneg  f 
            =  let 
                [g] = lcomponents nom f
                fs' = add g fs
               in
              [node{forms=fs'}]

-- The list of pending formulas starts with an alpha formula: 
-- add the components alpha_i to the node. 

  | isAlpha f = 
              let 
                fs' = nub $ (lcomponents nom f) ++ fs
              in 
    [node{forms=fs'}]
   
-- The list of pending formulas starts with a beta formula: 
-- split the node and add a component beta_i to each new branch. 

  | isBeta  f = [ node{forms=(f':fs)} | f' <- lcomponents nom f ]

-- The list of pending formulas starts with an A formula (@ k phi).
-- Add { @ m phi' | m in D } where D is 
-- the domain of the node, to the list of pending formulas, and store 
-- phi' as a universal constraint. 

  | isA   f = let 
                newfs  = [ At n g | n <- (dom node), 
                                    g <- components f ]
                fs'    = nub $ fs ++ newfs
                [f']   = components f
                ufs'   = nub (f':(ufs node))
              in
    checkNdNom node{ufs = ufs',
                    forms = fs'}

-- The list of pending formulas starts with an E formula (@ k phi).
-- Take a fresh nominal n, add it to the domain of the node, 
-- add (@ n phi') and { @ n psi | psi in U } to the list 
-- of pending formulas.

  | isE   f = let 
                n      = N (NomSymbol (idx node))
                dom'   = add n (dom node)
                ls     = lcomponents n f
                us     = [ At n g | g <- (ufs node) ]
                fs'    = nub $ fs ++ ls ++ us
              in
    [node{idx=(succ $ idx node), dom=dom', forms=fs'}]

-- The list of pending formulas starts with a [i] formula (@k phi).
-- Add the list [@ m phi' | k<i>m in A ], 
-- where A is the list of access formulas of the node, to the list of
-- pending formulas, and store the [i] formula as a box
-- constraint. Actually, for convenience, we store (k,i,phi').

  | isBox   f  && (not $ isInvRel f)
        = let
                r      = getRel f
                newfs  = [ At n g | (m,s,n) <- (accs node),
                                     g      <- components f,
                                     m == nom, s == r           ]
                fs'    = nub $ fs ++ newfs
                boxes' = nub $
                          [(nom,r,g) | g <- components f] ++ (boxes node)
              in
    checkNdNom node{boxes=boxes',forms=fs'}

-- The list of pending formulas starts with a [-i] formula 
-- (@k phi). Add the list [@ m phi' | m<i>k in A]
-- where A is the list of access formulas of the node, to the list of
-- pending formulas, and store the [-i] formula as a converse box
-- constraint.  Actually, for convenience we store (k,i,phi').

  | isBox  f && (isInvRel f)
      = let
                r       = getRel f
                newfs   = [ At n g | (n,s,m) <- (accs node),
                                      g      <- components f, 
                                      m == nom, s == r           ]
                fs'     = nub $ fs ++ newfs
                cboxes' = nub $
                           [(nom,r,g) | g <- components f] ++ (cboxes node)
              in
    checkNdNom node{cboxes=cboxes', forms=fs'}

-- The list of pending formulas starts with a diamond formula: use the
-- node index i to generate a fresh nominal constant n_i, increment
-- the node index, add (k<j>n_i) to the access list of the node, and put
-- (@ n_i phi'), where phi' is the component of the diamond
-- formula, on the list of pending formulas.  Also, generate appropriate
-- formulas for n_i from the universal constraints and from the 
-- box constraints on k, and append them to the list of pending formulas.

  | isDiamond f && (not $ isInvRel f)
      =
             let 
               n     = N (NomSymbol (idx node))
               idx'  = succ $ idx node
               r     = getRel f
               accs' = (nom,r,n):(accs node)
               dom'  = add n (dom node)
               ls    = lcomponents n f
               us    = [ At n g   | g <- (ufs node)  ]
               bs    = [ At n g | (m,s,g) <- (boxes node),
                                   m == nom, s == r  ]
               fs'   = nub $ fs ++ ls ++ us ++ bs
             in
    [node{idx=idx', dom=dom', accs=accs', forms=fs'}]

-- The list of pending formulas starts with a inverse diamond
-- formula: use the node index i to generate a fresh nominal constant
-- n_i, increment the node index, add (n_i<j>k) to the access list of
-- the node, generate the appropriate formulas for n_i from the converse
-- box constraints of the node, and append them, together with the
-- component of the <-> formula, to the list of pending formulas.

  | isDiamond f && (isInvRel f)
      =
             let 
               n      = N (NomSymbol (idx node))
               idx'   = succ $ idx node
               r      = getRel f
               accs'  = (n,r,nom):(accs node)
               dom'   = add n (dom node)
               ls     = lcomponents n f
               us     = [ At n g | g <- (ufs node)     ]
               cs     = [ At n g | (m,s,g) <- (cboxes node),
                                    m == nom, s == r  ]
               fs'    = nub $ fs ++ ls ++ us ++ cs
              in
    [node{idx = idx', dom=dom', accs=accs', forms=fs'}]

-- The list of pending formulas starts with an @ formula (@k @n phi)
-- (or (@ k - @ n phi)): add (@ n phi) (or (@ n - phi)) to the
-- list of pending formulas.

  | isLabel f
            = let 
                fs'  = add f' fs
                n    = getLabel f
                [f'] = lcomponents n f
              in
    [node{forms=fs'}] 

-- The list of pending formulas starts with a down-arrow formula: add
-- its component to the list of pending formulas, after the appropriate
-- substitution.

  | isDown  f
            = let 
                x   = binder f
                [g] = components f
                f'  = At nom (appF (V (StateVar x),nom) g)
                fs' = add f' fs 
              in 
    [node{forms=fs'}]
 where ((At nom f):fs) = forms node

step nd = error $ "error step: " ++ show nd
  
-- These are all the possible cases, so this ends the treatment of 
-- a single tableau expansion step. 

-- A tableau node is fully expanded (complete) if its list of pending
-- formulas is empty.

complete :: Node -> Bool 
complete node | null $ forms node = True
complete  _                       = False

-- A tableau is complete if consists of complete nodes: 

completeT :: Tableau -> Bool
completeT = all complete

-- Expand a tableau in a fair way by performing an expansion 
-- step on a (incomplete) node and moving the result to 
-- the end of the node list. 

fullExpand :: Tableau -> Tableau 
fullExpand []           = []
fullExpand (node:nodes) = if complete node then node:(fullExpand nodes)
                          else fullExpand (nodes ++ newnodes) 
    where newnodes = step node

-- In general, we are not interested in generating all models for 
-- a satisfiable formula: one model is enough. This allows for 
-- a considerable reduction.

expand :: Tableau -> Tableau 
expand []           = []
expand (node:nodes) = 
  if complete node then [node]
  else expand (nodes ++ newnodes) 
     where newnodes = step node

-- Tableau development for a given number of steps. Result of 
-- [] indicates failure to decide in that many steps. 

develop :: Int -> Tableau -> [Tableau] 
develop = expandN
  where 
    expandN _ []       = [[]]
    expandN 0 (nd:_)   = if complete nd then [[nd]] else [] 
    expandN n (nd:nds) = if complete nd
                          then [[nd]] 
                          else expandN (n-1) (nds ++ newnodes) 
        where newnodes = step nd

{- Cautious Tableau Expansion -}

-- Tableau expansion according to the `trial and error' versions of the
-- E, Diamond and Cdia rules is useful for finding minimal
-- models. In cautious tableau expansion we reuse existing nominals, and
-- we should check carefully whether this disturbs our constraints
-- invariant. The following functions take care of this:

noAccTo, noAccFrom :: [(Nom,Rel,Nom)] -> Nom -> Rel -> Bool
noAccTo   accs_ m r = null [ (k,r,m) | (k,r',m') <- accs_, r==r', m==m' ]
noAccFrom accs_ m r = null [ (m,r,k) | (m',r',k) <- accs_, r==r', m==m' ]

-- Thus, if (noAccTo accs m r) is true at a node, where accs
-- is the list of access arrows of the node, this means that there 
-- is no arrow (x <r> m) at the
-- node. This means in turn that adding a new r arrow that
-- points to m may disturb the box constraint invariant. Similarly, 
-- truth of (noAccFrom accs m r) at a node, accs
-- is the list of access arrows of the node, indicates that the addition 
-- of a new r-relation arrow that departs from m may violate 
-- the converse box constraint invariant of the node. 
-- 
-- We are ready now to replace the step function by the following
-- alternative:

cautiousStep :: Node -> Tableau

-- Cautious step are like ordinary steps, except for the cases where
-- the formula to be decomposed is a E, Diamond and Cdia formula.
-- 
-- If the function is called for a node  N with an empty pending formula
-- list, again, there is nothing left to do, and we return [N].
 
cautiousStep node | null $ forms node = [node]

-- If the list of pending formulas starts with an E formula, we branch
-- to all the possible ways of letting the existential obligation be
-- fulfilled by an existing nominal, and append the result of doing the
-- extension step that introduces a fresh nominal. Note that no arrows 
-- are added, so no box or converse box constraints can be violated. Also, 
-- no nominals are added, so no universal constraints can be violated. 

cautiousStep node 
  | isE   f = 
    [ node{forms = (nub ((lcomponents n f) ++ fs))} | n <- (dom node)]
    ++
    (step node)

-- If the list of pending formulas starts with a Diamond formula, 
-- we branch to all the ways of letting an existing nominal discharge
-- the existential obligation, and append the result of the
-- expansion step that introduces a fresh nominal. Now we have to 
-- take measures to ensure that the invariant for the box constraints 
-- gets restored, if necessary. 

  | isDiamond f && (not $ isInvRel f)
     =
    let r = getRel f in 
    [ node{accs= (add (nom,r,n) (accs node)),
           forms= (nub ((lcomponents n f) 
                   ++ fs 
                   ++ [ At n g | (m,s,g) <- (boxes node), 
                                  m == nom, s == r, 
                                  noAccTo (accs node) n r ]))}
             | n <- (dom node) ]
     ++
    (step node) 

-- If the list of pending formulas starts with a Cdia formula, we
-- branch to all the ways of letting an existing individual discharge the
-- existential obligation, and append the result of the expansion step
-- that introduces a fresh nominal.

  | isDiamond f && (isInvRel f)
     =
    let r = getRel f in 
    [ node{accs=(add (n,r,nom) (accs node)),
           forms= (nub ((lcomponents n f) 
                    ++ fs 
                    ++ [ At n g | (m,s,g) <- (cboxes node), 
                                  m == nom, s == r, 
                                  noAccFrom (accs node) n r ])) }
     | n  <- (dom node)]
     ++
    (step node)

-- In all other cases, we just perform a regular step: 

 | otherwise = step node
 where ((At nom f):fs) = forms node

{- Theorem Proving -}

-- The function initTab creates an initial tableau for a
-- formula. The initial tableau for phi is just one node, with list of
-- pending formulas [@ m phi], where m is a fresh nominal. We assume
-- that no nominals of the form (N i) appear in the formula. The
-- node index is set to the index of the first fresh constant nominal,
-- i.e., 1.

initTab :: Form -> Tableau 
initTab form = 
   [Nd {idx = 1,
        dom = dom',
        neqs = [], accs = [], ufs = [],
        boxes = [], cboxes = [], pos = [],
        neg = [], forms= [At nom form]
       }
   ]
  where nom  = (N (NomSymbol 0))
        dom' =  nom : (nomsInForm form)

-- The function refuteF tries to refute a formula by expanding 
-- a tableau for it, and returning True if the tableau closes, 
-- False if it remains open. 

refuteF :: Form -> Bool
refuteF form = tableau == []
   where tableau = expand (initTab form)

-- To prove that a formula is a theorem, feed its negation to the refutation
-- function: 

thm :: Form -> Bool
thm = refuteF . Neg

-- Cautious expansion of a tableau:
cautiousExpand :: Tableau -> Tableau 
cautiousExpand []           = []
cautiousExpand (node:nodes) = 
  if complete node then [node]
  else cautiousExpand (nodes ++ newnodes) 
     where newnodes = cautiousStep node

-- Cautious tableau development for a given number of steps.
-- Return of [] indicates failure to decide in that many steps. 
cdevelop :: Int -> Tableau -> [Tableau] 
cdevelop _ []       = [[]]
cdevelop 0 (nd:_)   = if complete nd then [[nd]] else []       
cdevelop n (nd:nds) = if complete nd
                       then [[nd]] 
                       else cdevelop (n-1) (nds ++ newnodes) 
                      where newnodes = cautiousStep nd

{- Model Generation -}

extract :: Node -> String 
extract node =
  show (reverse (dom node)) ++ " "
   ++
  concat
  [ show n ++ show i ++ show m ++ " "
     | (n,i,m) <- reverse (accs node)]
   ++
  concat 
  [ "@" ++ show i ++ show p ++ " "
     | (i,p) <- reverse (pos node)]
   ++
  concat 
  [ "@" ++ show i ++ "-" ++ show p ++ " "
     | (i,p) <- reverse (neg node)]

-- Report on an expanded tableau, given a string indicating the 
-- kind of frame class. As we allow for the possibility that the tableau 
-- development was stopped at some treshold value, we have to 
-- check whether the tableau is complete.
-- If the tableau is non-empty, extract model from the first node.
 
report :: String -> Tableau -> IO()
report [] []       = putStrLn "not satisfiable"
report [] (node:_) = putStrLn $ "satisfiable:\n" ++ extract node
report frame [] =
  putStrLn $ "not satisfiable in \"" ++ frame ++ "\" frames"
report frame (node:_) =
  putStrLn $ "satisfiable in a \"" ++ frame ++ "\" frame:\n" ++ extract node

-- To check a formula for satisfiability, feed it to the proof engine
-- and report on the resulting tableau. 

sat :: Form -> IO ()
sat form = report [] tableau
    where tableau = expand (initTab form)

-- Check a formula for satisfiability, looking for a minimal model: 

msat :: Form -> IO ()
msat form = report [] tableau
    where tableau = cautiousExpand (initTab form)

{- Frame Properties -}

-- Here is a list of pure formulas (formulas without proposition letters) 
-- that define frame properties. In fact, any pure formula defines 
-- a frame condition, and characterizes a class of frames. 

-- To define functions for these, it is convenient to use 
-- a function for converting strings to formulas: 

str2form :: String -> Form 
str2form = P.parse . L.lexify

-- Here are the definitions of a number of frame classes
trans, k4, intrans, refl, kt, irrefl, symm     :: Form
kb, asymm, s4, kt4, s5, serial, kd, euclid, k5 :: Form
kdb, kd4, kd5, k45, kd45, kb4, ktb, antisymm   :: Form
trans     = str2form "D x [][]<~>x"
k4        = trans
intrans   = str2form "D x [][][~]-x"
refl      = str2form "D x <>x"
kt        = refl
irrefl    = str2form "D x []-x"
symm      = str2form "D x []<>x"
kb        = symm
asymm     = str2form "D x [][]-x"
s4        = str2form "D x (<>x & [][] <~>x)"
kt4       = s4
s5        = str2form "D x conj (<>x, []<>x, [][] <~>x)"
serial    = str2form "<>T"
kd        = serial
euclid    = str2form "D x [] D x1 @ x []<>x1"
k5        = euclid 
kdb       = str2form "(<>T & D x []<~>x)"
kd4       = str2form "(<>T & D x [][]<~>x)"
kd5       = str2form "(<>T & D x [] D x1 @ x []<>x1)"
k45       = str2form "D x([][]<~>x & [] D x1 @ x []<>x1)"
kd45      = str2form "D x conj (<>T, [][]<~>x , [] D x1 @ x []<>x1)"
kb4       = str2form "D x ([]<>x & [][] <~>x)"
ktb       = str2form "D x (<>x & []<>x)"
antisymm  = str2form "D x [] Dx1 [] (x -> x1)"


-- Convert formulas to test satisfiability on topological spaces with t0 and t1 axioms
-- WARNING work only on formulas whose relation is only the 0 relation
convertT0 :: Form -> Form
convertT0 f =
 if (not $ null ns)
  then Conj
        (f:(map (\(n1,n2) -> Impl (At n1 (Neg (Nom n2))) (Disj [At n1 (Box rel0 (Neg (Nom n2))), At n2 (Box rel0 (Neg (Nom n1)))]) ) nomCouples))
  else f
 where ns = nomsInForm f
       nomCouples = pairs ns
       rel0 = RelSymbol 0

pairs :: [a] -> [(a,a)]
pairs (hd:tl) = (pairs_ hd tl) ++ (pairs tl)
pairs [] = []

pairs_ :: a -> [a] -> [(a,a)]
pairs_ el as = map (\el2 -> (el,el2)) as

convertT1 :: Form -> Form
-- take all nominals, add A(<>i -> i) for all nominal i
convertT1 f =
 if (not $ null ns)
   then Conj
        [f,
         A $ Conj $ map (\nominal -> (Impl (Dia rel0 (Nom nominal)) (Nom nominal))) ns]
   else f
     where ns = nomsInForm f
           rel0 = RelSymbol 0


{- Generic Satisfiability Checking -}

-- Distinguish between two modes of satisfiability checking: 
-- Extend for extending with a new nominal at each encounter 
-- with a diamond, Try for trial and error extension, including
-- checking existing nominals. 

data Mode = Extend | Try deriving Eq

instance Show Mode where 
        show(Extend) = "E"
        show(Try)    = "T"

data TopoMode = TopoT0 | TopoT1 | NoTopo deriving Eq

-- If psi defines a frame property, then any model M satisfying (A psi)
-- will be in the frame class with that property. For suppose that
-- M does not have the frame property. Then there is a world w with
-- M , w |/= psi, hence M |/= A psi. Thus, we can
-- build an engine for the frame class of psi by loading the proof
-- engine with (A psi) as a universal constraint. This leads to the
-- following generic satisfiability checker (the first argument gives
-- the mode of satisfiability checking, the second argument lists the
-- formulas defining the frame class under consideration):

genSat  :: Mode -> [Form] -> Form -> IO()
genSat Extend [] form = sat form
genSat Try    [] form = msat form
genSat Extend [prop] form =
  report str tableau
   where 
    tableau   = expand inittab
    inittab   = [ Nd {idx = 1, dom = dom',
                      neqs = [], accs = [], ufs = [],
                      boxes = [], cboxes = [], pos = [],
                      neg = [],
                      forms = [(At nom form),At nom (A prop)]
                     }
                ]
    nom       = (N (NomSymbol 0))
    dom'      = nom : (nomsInForms [form,prop])
    str       = show prop
genSat Try    [prop] form =
  report str tableau
   where 
    tableau   = cautiousExpand inittab 
    inittab   = [ Nd {idx = 1, dom = dom',
                      neqs = [], accs = [], ufs = [],
                      boxes = [], cboxes = [], pos = [],
                      neg = [],
                      forms = [(At nom form),At nom (A prop)]
                     }
                ]
    nom       = (N (NomSymbol 0))
    dom'      = nom : (nomsInForms [form,prop])
    str       = show prop
genSat Extend props form =
  report str tableau
   where 
    tableau   = expand inittab
    inittab   = [ Nd {idx = 1, dom = dom',
                      neqs = [], accs = [], ufs = [],
                      boxes = [], cboxes = [], pos = [],
                      neg = [],
                      forms =[At nom form, At nom (A (Conj props)) ]
                     }
                ]
    nom       = (N (NomSymbol 0))
    dom'      = nom : (nomsInForms (form:props))
    str       = show (Conj props) 
genSat Try    props form =
  report str tableau
   where 
    tableau   = cautiousExpand inittab
    inittab   = [ Nd {idx = 1, dom = dom',
                      neqs = [], accs = [], ufs = [],
                      boxes = [], cboxes = [], pos = [],
                      neg = [],
                      forms = [At nom form, At nom (A (Conj props)) ]
                     }
                ]
    nom       = (N (NomSymbol 0))
    dom'      = nom : (nomsInForms (form:props))
    str       = show (Conj props) 

{- Formulas -}

-- A simple way to input formulas from files: 

satIO :: IO ()
satIO = do { 
            putStr "Input file: ";
            filename <- getLine;
            fstring <- readFile filename;
            let { form = str2form fstring; };
            putStr ("Formula: " ++ show form ++ "\n");
            sat form
           }

msatIO :: IO ()
msatIO = do { 
             putStr "Input file: ";
             filename <- getLine;
             fstring <- readFile filename;
             let { form = str2form fstring; };
             putStr ("Formula: " ++ show form ++ "\n");
             msat form
            }

