import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72180

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656355 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72180

theorem PEqualNP.Outside.L_meta_72180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656355 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72180.witness, PEqualNP.Outside.L_meta_72180.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72180.witness_represents⟩
