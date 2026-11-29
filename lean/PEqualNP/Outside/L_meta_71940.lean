import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71940

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [13, 1]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.and, [20, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561317 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71940

theorem PEqualNP.Outside.L_meta_71940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561317 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71940.witness, PEqualNP.Outside.L_meta_71940.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71940.witness_represents⟩
