import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70189

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [17, 11]⟩, ⟨GateOp.or, [20, 5]⟩, ⟨GateOp.and, [19, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770020 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70189

theorem PEqualNP.Outside.L_meta_70189 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770020 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70189.witness, PEqualNP.Outside.L_meta_70189.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70189.witness_represents⟩
