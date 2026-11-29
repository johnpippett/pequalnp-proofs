import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71994

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565453 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71994

theorem PEqualNP.Outside.L_meta_71994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565453 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71994.witness, PEqualNP.Outside.L_meta_71994.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71994.witness_represents⟩
