import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70273

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.and, [10, 3]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950689 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70273

theorem PEqualNP.Outside.L_meta_70273 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950689 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70273.witness, PEqualNP.Outside.L_meta_70273.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70273.witness_represents⟩
