import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70474

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [18, 4]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065831 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70474

theorem PEqualNP.Outside.L_meta_70474 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065831 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70474.witness, PEqualNP.Outside.L_meta_70474.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70474.witness_represents⟩
