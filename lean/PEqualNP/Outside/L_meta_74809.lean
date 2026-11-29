import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74809

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.not, [19]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985967 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74809

theorem PEqualNP.Outside.L_meta_74809 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985967 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74809.witness, PEqualNP.Outside.L_meta_74809.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74809.witness_represents⟩
