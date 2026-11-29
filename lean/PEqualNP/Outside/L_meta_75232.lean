import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75232

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144301 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75232

theorem PEqualNP.Outside.L_meta_75232 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144301 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75232.witness, PEqualNP.Outside.L_meta_75232.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75232.witness_represents⟩
