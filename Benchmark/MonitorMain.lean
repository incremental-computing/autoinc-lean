module
public import Benchmark.List.Examples.Monitor
@[expose] public section

def main : IO Unit :=
  Monitor.Benchmark.runCSV
