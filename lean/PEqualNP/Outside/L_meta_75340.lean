import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75340

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [12, 3]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 11]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537251 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75340

theorem PEqualNP.Outside.L_meta_75340 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537251 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75340.witness, PEqualNP.Outside.L_meta_75340.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75340.witness_represents⟩
