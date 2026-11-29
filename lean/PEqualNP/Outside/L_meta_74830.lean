import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74830

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [19, 5]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057633 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74830

theorem PEqualNP.Outside.L_meta_74830 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057633 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74830.witness, PEqualNP.Outside.L_meta_74830.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74830.witness_represents⟩
