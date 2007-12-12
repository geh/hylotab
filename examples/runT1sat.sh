#!/bin/bash

BINPATH="../dist/build/hylotab/hylotab"
UNSATPATH="T1sat"              # directory where examples are

for file in `ls ${UNSATPATH}/*`;
do echo $file;${BINPATH} --t1 -f $file $1 $2 $3 $4;
done


