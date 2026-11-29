import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75172

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [5, 17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080815 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75172

theorem PEqualNP.Outside.L_meta_75172 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080815 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75172.witness, PEqualNP.Outside.L_meta_75172.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75172.witness_represents⟩
