HyLoTab is a proof-of-concept tableaux prover for
hybrid logics.

## Background

HyLoTab implements a tableaux prover for hybrid logics based on the
constraint tableaux calculus described in:

> Jan van Eijck, *Constraint Tableaux for Hybrid Logics*, 2002.

The prover supports:

- nominals and equality by substitution
- modal operators and converse modalities
- the universal modality
- frame-condition axioms (e.g. `S4`, `S5`, `K4`, `KD45`)
- minimal-model search through cautious tableau expansion

The implementation is organized around three modules:

* `Main.hs` : Command-line interface
* `Form.hs` : Abstract syntax and parsing
* `Hylotab.hs` : Tableau expansion and satisfiability checking

## Authors

* Jan van Eijck
* Guillaume Hoffmann


