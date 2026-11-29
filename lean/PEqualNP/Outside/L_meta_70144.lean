import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70144

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [19, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70144

theorem PEqualNP.Outside.L_meta_70144 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790118 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70144.witness, PEqualNP.Outside.L_meta_70144.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70144.witness_represents⟩
