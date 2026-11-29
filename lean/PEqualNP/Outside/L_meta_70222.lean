import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70222

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803845 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70222

theorem PEqualNP.Outside.L_meta_70222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803845 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70222.witness, PEqualNP.Outside.L_meta_70222.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70222.witness_represents⟩
