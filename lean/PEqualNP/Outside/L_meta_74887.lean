import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74887

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080803 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74887

theorem PEqualNP.Outside.L_meta_74887 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080803 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74887.witness, PEqualNP.Outside.L_meta_74887.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74887.witness_represents⟩
