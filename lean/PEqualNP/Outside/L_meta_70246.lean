import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70246

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836644 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70246

theorem PEqualNP.Outside.L_meta_70246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836644 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70246.witness, PEqualNP.Outside.L_meta_70246.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70246.witness_represents⟩
