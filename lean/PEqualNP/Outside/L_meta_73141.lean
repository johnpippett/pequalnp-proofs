import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73141

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [24, 20]⟩, ⟨GateOp.not, [25]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619303 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73141

theorem PEqualNP.Outside.L_meta_73141 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619303 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73141.witness, PEqualNP.Outside.L_meta_73141.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73141.witness_represents⟩
