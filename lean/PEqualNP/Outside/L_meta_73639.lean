import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73639

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.and, [20, 16]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24886761 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73639

theorem PEqualNP.Outside.L_meta_73639 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24886761 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73639.witness, PEqualNP.Outside.L_meta_73639.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73639.witness_represents⟩
