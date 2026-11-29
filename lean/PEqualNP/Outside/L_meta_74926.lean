import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74926

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.or, [21, 25]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081068 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74926

theorem PEqualNP.Outside.L_meta_74926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081068 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74926.witness, PEqualNP.Outside.L_meta_74926.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74926.witness_represents⟩
