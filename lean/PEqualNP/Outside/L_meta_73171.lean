import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73171

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620263 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73171

theorem PEqualNP.Outside.L_meta_73171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620263 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73171.witness, PEqualNP.Outside.L_meta_73171.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73171.witness_represents⟩
