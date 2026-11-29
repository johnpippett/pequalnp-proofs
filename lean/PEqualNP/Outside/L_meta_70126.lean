import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70126

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [15, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788065 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70126

theorem PEqualNP.Outside.L_meta_70126 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788065 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70126.witness, PEqualNP.Outside.L_meta_70126.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70126.witness_represents⟩
