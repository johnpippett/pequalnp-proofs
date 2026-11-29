import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72078

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [4, 4]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [18, 1]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.or, [21, 21]⟩, ⟨GateOp.or, [17, 3]⟩, ⟨GateOp.or, [23, 18]⟩, ⟨GateOp.or, [25, 22]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609829 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72078

theorem PEqualNP.Outside.L_meta_72078 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609829 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72078.witness, PEqualNP.Outside.L_meta_72078.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72078.witness_represents⟩
