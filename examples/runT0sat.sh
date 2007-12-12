#!/bin/bash

BINPATH="../dist/build/hylotab/hylotab"
UNSATPATH="T1sat"              # directory where examples are
UNSATPATH2="T0satT1unsat"

for file in `ls ${UNSATPATH}/*`;
do echo $file;${BINPATH} --t0 -f $file $1 $2 $3 $4;
done

for file in `ls ${UNSATPATH2}/*`;
do echo $file;${BINPATH} --t0 -f $file $1 $2 $3 $4;
done

