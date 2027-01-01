Interrupt the second test, then compare both fresh-process and same-process
retries with direct verification from the same starting snapshot.

  $ sh interruption.sh production full
  $ sh interruption.sh matching full
  $ sh interruption.sh production full prior
  $ sh interruption.sh matching full prior
  $ sh interruption.sh production incremental
  $ sh interruption.sh matching incremental
