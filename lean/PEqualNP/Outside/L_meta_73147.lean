import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73147

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620129 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73147

theorem PEqualNP.Outside.L_meta_73147 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620129 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73147.witness, PEqualNP.Outside.L_meta_73147.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73147.witness_represents⟩
