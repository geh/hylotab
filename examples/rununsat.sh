#!/bin/bash

BINPATH="../dist/build/hylotab/hylotab"
FORMPATH="unsat"

for file in `ls ${FORMPATH}/*`;
do echo $file;${BINPATH} $1 $2 $3 $4 $file;
done


