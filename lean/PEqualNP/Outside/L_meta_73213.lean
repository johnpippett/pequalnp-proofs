import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73213

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [19, 2]⟩, ⟨GateOp.and, [20, 18]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.not, [21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620389 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73213

theorem PEqualNP.Outside.L_meta_73213 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620389 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73213.witness, PEqualNP.Outside.L_meta_73213.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73213.witness_represents⟩
