import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70261

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [12, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920035 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70261

theorem PEqualNP.Outside.L_meta_70261 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920035 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70261.witness, PEqualNP.Outside.L_meta_70261.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70261.witness_represents⟩
