{
{-# OPTIONS_GHC -w #-}

module HylotabParse (parse)
 
where 

import HyLo.InputFile.Lexer ( Token(..), FilePos, line, col )
import Form

}
  
%name parse
%tokentype { (Token,FilePos) }

%token 
             begin           { (TokenBegin    , _) }
             end             { (TokenEnd      , _) }
             at1             { (TokenAt       , _) }
             at2             { (TokenAt2      , _) }
             down            { (TokenDown     , _) }
             prop            { (TokenProp $$  , _) }
             nom             { (TokenNom $$   , _) }
             var             { (TokenVar $$   , _) }
             true            { (TokenTrue     , _) }
             false           { (TokenFalse    , _) }
             neg             { (TokenNeg      , _) }
             and             { (TokenAnd      , _) }
             or              { (TokenOr       , _) }
             dimp            { (TokenDimp     , _) }
             imp             { (TokenImp      , _) }
             ubox            { (TokenUBox     , _) }
             udia            { (TokenUDia     , _) }
             box             { (TokenBox $$   , _) }
             dia             { (TokenDia $$   , _) }
             '('             { (TokenOB       , _) }
             ')'             { (TokenCB       , _) }
             ';'             { (TokenSC       , _) }
             '.'             { (TokenDot      , _) }

%left ';'
%right imp
%right dimp
%left or
%left and
%left box dia neg udia ubox
%right down
%right at1
%%

Input :: {Form}
Input : begin Form end          { $2 }

Form :: {Form}
Form : 
       true                     { Bool True }
     | false                    { Bool False }
     | nom                      { Nom (C $1) }
     | var                      { Nom (V $1) }
     | prop                     { Prop $1    }
     | ubox Form                { A $2  }
     | udia Form                { E $2  }
     | dia Form                 { Dia $1 $2  }
     | box Form                 { Box $1 $2  }
     | Form dimp Form           { Conj [Impl $1 $3,Impl $3 $1]  }
     | Form imp Form            { Impl $1 $3 }
     | neg Form                 { Neg $2 }
     | Form and Form            { Conj (flattenConj [$1,$3]) }
     | Form ';' Form            { Conj (flattenConj [$1,$3]) } 
     | Form or Form             { Disj (flattenDisj [$1,$3]) }
     | nom at1 Form             { At (C $1) $3 }
     | at2 nom Form %prec at1   { At (C $2) $3 }
     | var at1 Form             { At (V $1) $3 }
     | at2 var Form %prec at1   { At (V $2) $3 }
     | down '(' var  Form ')'        { Down $3 $4  }
     | down var '.' Form %prec down  { Down $2 $4  }
     | '(' Form ')'             { $2 }


{
happyError :: [(Token, FilePos)] -> a
happyError []          = error "Unexpected end of file!"
happyError ((_, fp):_) = error ("Parse error near line " ++
                                   (show $ line fp) ++
                                   ", col. " ++
                                   (show $ col fp))

}
     
