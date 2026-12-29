#!/bin/bash

set -ex

if [[ "$(uname)" == CYGWIN* ]]
then
  ANTLR_COMMAND="antlr.bat"
  ANTLR_PATH="c:/Soft/antlr/antlr.jar"
else
  ANTLR_COMMAND="antlr"
  ANTLR_PATH="~/Soft/antlr/antlr.jar"
fi

$ANTLR_COMMAND C.g4 -package io.vlinx.image.analyzer.parser.c -visitor -listener

if [ "$1" == "compile" ]; then
    javac -cp $ANTLR_PATH *.java
fi