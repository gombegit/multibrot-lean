/-  Exact marked-lift transport gives the actual finite piece
homotopy, by convexity of the SAME target disk. This is the
connection from PieceQc's normalized endpoint to Side's τ/σ. -/
module
public import GeneralMultibrot.ActualB14PieceQcRelativeMaps
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2600000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_relative_piece_exact_lift_class {ι:Type*}{r K:ℝ}{A B:MarkedRegion (ι:=ι) r}
    (D:RelativeMap A.toRegion B.toRegion K)(i:ι)(hMark:D.L (A.u i)=B.u i)
    {g h u v:ℝ→ℂ}(U:FullPath 𝔻 0 (A.u i) u)(V:FullPath 𝔻 0 (B.u i) v)
    (hA:EqOn (A.p∘u) g (Icc 0 1))(hB:EqOn (B.p∘v) h (Icc 0 1)):
    Lnd B.O (D.H∘g) h:=by
  have U':FullPath 𝔻 0 (B.u i) (D.L∘u):=by
    have h:FullPath 𝔻 (D.L 0) (D.L (A.u i)) (D.L∘u):=
      ⟨D.hL.comp U.1 U.2.1, D.mL.comp U.2.1, congrArg D.L U.2.2.1, congrArg D.L U.2.2.2⟩
    simpa only[D.pinL,hMark] using h
  have hc:=actual_convex_projection_class (convex_ball (0:ℂ) 1) B.cover.diff.continuousOn B.cover.maps U' V
  exact hc.congr (fun t ht=>by simp only[Function.comp_apply];rw[D.sqL _ (U.2.1 ht)]; exact congrArg D.H (hA ht)) hB

/-- A sewn homeomorphism agrees with the chosen local map on
this actual piece; monotonicity then gives the full finite-mark
complement class, not a merely abstract disk class. -/
theorem actual_sewn_piece_exact_class {ι:Type*}{r K:ℝ}{A B:MarkedRegion (ι:=ι) r}
    (D:RelativeMap A.toRegion B.toRegion K)(J:ℂ→ℂ)(i:ι)(hMark:D.L (A.u i)=B.u i)
    {O:Set ℂ}(hO:B.O⊆O){g h u v:ℝ→ℂ}
    (U:FullPath 𝔻 0 (A.u i) u)(V:FullPath 𝔻 0 (B.u i) v)
    (hA:EqOn (A.p∘u) g (Icc 0 1))(hB:EqOn (B.p∘v) h (Icc 0 1))
    (hJ:EqOn J D.H A.O):Lnd O (J∘g) h:=by
  have hC:=actual_relative_piece_exact_lift_class D i hMark U V hA hB
  refine (hC.mono hO).congr ?_ (fun t _=>rfl)
  intro t ht
  exact (hJ ((hA ht) ▸ A.cover.maps (U.2.1 ht))).symm

end GeneralMultibrot.ActualB14PieceQc
