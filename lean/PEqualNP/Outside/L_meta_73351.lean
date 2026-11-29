import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73351

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [9, 9]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624487 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73351

theorem PEqualNP.Outside.L_meta_73351 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624487 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73351.witness, PEqualNP.Outside.L_meta_73351.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73351.witness_represents⟩
