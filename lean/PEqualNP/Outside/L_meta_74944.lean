import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74944

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [16, 16]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.and, [20, 25]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29087215 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74944

theorem PEqualNP.Outside.L_meta_74944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29087215 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74944.witness, PEqualNP.Outside.L_meta_74944.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74944.witness_represents⟩
