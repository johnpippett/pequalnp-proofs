import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74872

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080673 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74872

theorem PEqualNP.Outside.L_meta_74872 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080673 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74872.witness, PEqualNP.Outside.L_meta_74872.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74872.witness_represents⟩
