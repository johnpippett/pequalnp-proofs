import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70104

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [12, 14]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741607 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70104

theorem PEqualNP.Outside.L_meta_70104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741607 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70104.witness, PEqualNP.Outside.L_meta_70104.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70104.witness_represents⟩
