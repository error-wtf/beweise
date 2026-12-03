import ClosureReference
open Ref
def cases := (List.range 512).flatMap fun edges => (List.range 8).map fun good =>
 let rs := (List.range 3).map fun i => (good.testBit i, (List.range 3).filter fun j => edges.testBit (3*i+j))
 (blocked rs).foldl (fun (k : Nat) i => k + 2^i) 0
#eval IO.println (String.intercalate "," (cases.map toString))
