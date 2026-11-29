import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70291

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12954855 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70291

theorem PEqualNP.Outside.L_meta_70291 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12954855 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70291.witness, PEqualNP.Outside.L_meta_70291.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70291.witness_represents⟩
