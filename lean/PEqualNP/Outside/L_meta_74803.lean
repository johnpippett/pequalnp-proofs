import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74803

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [9, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983919 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74803

theorem PEqualNP.Outside.L_meta_74803 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983919 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74803.witness, PEqualNP.Outside.L_meta_74803.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74803.witness_represents⟩
