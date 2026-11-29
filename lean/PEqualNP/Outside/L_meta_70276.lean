import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.and, [20, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950692 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70276

theorem PEqualNP.Outside.L_meta_70276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950692 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70276.witness, PEqualNP.Outside.L_meta_70276.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70276.witness_represents⟩
