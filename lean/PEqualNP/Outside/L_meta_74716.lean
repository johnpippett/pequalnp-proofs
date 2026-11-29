import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74716

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [7, 7]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [19, 14]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.not, [23]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958315 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74716

theorem PEqualNP.Outside.L_meta_74716 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958315 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74716.witness, PEqualNP.Outside.L_meta_74716.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74716.witness_represents⟩
