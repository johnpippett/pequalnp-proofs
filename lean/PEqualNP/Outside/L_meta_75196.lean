import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75196

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142183 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75196

theorem PEqualNP.Outside.L_meta_75196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142183 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75196.witness, PEqualNP.Outside.L_meta_75196.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75196.witness_represents⟩
