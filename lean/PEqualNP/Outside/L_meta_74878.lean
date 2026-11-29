import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74878

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.and, [20, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080739 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74878

theorem PEqualNP.Outside.L_meta_74878 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080739 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74878.witness, PEqualNP.Outside.L_meta_74878.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74878.witness_represents⟩
