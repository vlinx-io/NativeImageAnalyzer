#!/bin/bash

set -ex

if [[ "$(uname)" == CYGWIN* ]]
then
  ANTLR_COMMAND="antlr.bat"
  ANTLR_PATH="c:/Soft/antlr/antlr.jar"
else
  ANTLR_COMMAND="antlr"
  ANTLR_PATH="/opt/homebrew/Cellar/antlr/4.13.1/antlr-4.13.1-complete.jar"
fi

$ANTLR_COMMAND Statement.g4 -package io.vlinx.image.analyzer.parser.statement -visitor -listener

if [ "$1" == "compile" ]; then
    javac -cp $ANTLR_PATH *.java
fi