import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72186

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [23, 16]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [22, 24]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656362 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72186

theorem PEqualNP.Outside.L_meta_72186 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656362 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72186.witness, PEqualNP.Outside.L_meta_72186.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72186.witness_represents⟩
