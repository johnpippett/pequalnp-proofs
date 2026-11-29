import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71922

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561125 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71922

theorem PEqualNP.Outside.L_meta_71922 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561125 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71922.witness, PEqualNP.Outside.L_meta_71922.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71922.witness_represents⟩
