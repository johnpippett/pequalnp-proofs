import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73165

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [8]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.and, [14, 17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620259 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73165

theorem PEqualNP.Outside.L_meta_73165 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620259 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73165.witness, PEqualNP.Outside.L_meta_73165.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73165.witness_represents⟩
