import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74836

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [12, 12]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.and, [20, 18]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74836

theorem PEqualNP.Outside.L_meta_74836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74836.witness, PEqualNP.Outside.L_meta_74836.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74836.witness_represents⟩
