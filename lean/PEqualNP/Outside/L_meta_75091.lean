import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75091

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [12, 13]⟩], 15⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004775 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75091

theorem PEqualNP.Outside.L_meta_75091 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004775 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75091.witness, PEqualNP.Outside.L_meta_75091.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75091.witness_represents⟩
