/-  Actual recursive fill of one physical Side bush. A child map
is used only inside its own physical unit disk; the relative
piece map is retained exactly on the whole open middle piece.
The same uniform local K propagates upward with no growth factor. -/
module
public import GeneralMultibrot.ActualB14SideNestedPhysicalRegion
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5000000

structure ActualRoundLocalMap {ι:Type*}[Fintype ι]{r:ℝ}(P Q:RoundAtlas ι r)(K:ℝ) where
  A:Region (ι:=Option ι) r
  B:Region (ι:=Option ι) r
  regA:A.O=pieDomain P.A P.B r
  regB:B.O=pieDomain Q.A Q.B r
  colA:A.φ=pieCollar P.A P.B
  colB:B.φ=pieCollar Q.A Q.B
  D:RelativeMap A B K

structure FilledPhysicalSideMap (χ ψ:ℂ≃ₜℂ)(r Λ K:ℝ) where
  H:ℂ≃ₜℂ
  out:∀z,1≤Λ*‖χ z‖→H z=ψ.symm (χ z)
  invout:∀z,1≤Λ*‖ψ z‖→H.symm z=χ.symm (ψ z)
  qc:∀z,‖χ z‖<r→BoundedLocalQC H z K

lemma actual_scaled_patch_is_ordinary (A B:ℂ≃ₜℂ){Λ:ℝ}(hΛ:0<Λ)(z:ℂ):
    (sideScaleChart B hΛ).symm (sideScaleChart A hΛ z)=B.symm (A z):=by
  apply (sideScaleChart B hΛ).injective
  rw[(sideScaleChart B hΛ).apply_symm_apply]
  change (Λ:ℂ)*A z=(Λ:ℂ)*B (B.symm (A z))
  rw[B.apply_symm_apply]

variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ K:ℝ}
    (S:ActualSideMetrics hd a p l r Λ R C δ)(T:ActualSideMetrics hd b p l r Λ R C δ)

/-- One actual intermediate recursive step. Child homeomorphisms
are used at precisely their own physical residue, preserving all
outer chart laws and local K. -/
theorem actual_side_middle_fill_step (hr:1<r)(hΛ:r≤Λ)(hK:2≤K)(j i:ℕ)(hi:i<p (l*j))
    (D:ActualRoundLocalMap (actual_side_middle_round_atlas S (hr.le.trans hΛ) j i hi)
      (actual_side_middle_round_atlas T (hr.le.trans hΛ) j i hi) K)
    (H:∀k:SideMiddleIndex p l j i,FilledPhysicalSideMap (S.χ (j+1) (sideMidIndexVal k)) (T.χ (j+1) (sideMidIndexVal k)) r Λ K):
    ∃G:FilledPhysicalSideMap (S.χ j i) (T.χ j i) r Λ K,
      EqOn G.H D.D.H D.A.O∧EqOn G.H.symm D.D.I D.B.O∧
      ∀k,EqOn G.H (H k).H {z:ℂ|‖S.χ (j+1) (sideMidIndexVal k) z‖<1}:=by
  let P:=actual_side_middle_round_atlas S (hr.le.trans hΛ) j i hi
  let Q:=actual_side_middle_round_atlas T (hr.le.trans hΛ) j i hi
  have hΛ0:0<Λ:=zero_lt_one.trans (hr.trans_le hΛ)
  have hCut(x:ℝ)(hx:0≤x)(h:1/r<x):1≤Λ*x:=by
    have h1:=mul_lt_mul_of_pos_left h (zero_lt_one.trans hr)
    rw[mul_one_div_cancel (ne_of_gt (zero_lt_one.trans hr))] at h1
    exact h1.le.trans (mul_le_mul_of_nonneg_right hΛ hx)
  have hout:∀k z,1/r<‖P.B k z‖→(H k).H z=patchInner P Q k z:=
    fun k z hz=>(H k).out z (hCut _ (norm_nonneg _) hz)
  have hiout:∀k z,1/r<‖Q.B k z‖→(H k).H.symm z=patchInner Q P k z:=
    fun k z hz=>(H k).invout z (hCut _ (norm_nonneg _) hz)
  have hm(k:SideMiddleIndex p l j i):MapsTo (H k).H {z:ℂ|‖P.B k z‖<1} {z:ℂ|‖Q.B k z‖<1}:=
    (actual_child_mapping_from_outer_coordinate hr (P.B k) (Q.B k) (H k).H (hout k) (hiout k)).1
  have hmi(k:SideMiddleIndex p l j i):MapsTo (H k).H.symm {z:ℂ|‖Q.B k z‖<1} {z:ℂ|‖P.B k z‖<1}:=
    (actual_child_mapping_from_outer_coordinate hr (P.B k) (Q.B k) (H k).H (hout k) (hiout k)).2
  obtain ⟨G,hG,hGi,hGo,hGio,hGc,_⟩:=actual_fill_round_piece_homeomorph P Q hr D.D D.regA D.regB D.colA D.colB
    (fun k=>(H k).H) hout hiout hm hmi
  have hOut:∀z,1≤Λ*‖S.χ j i z‖→G z=(T.χ j i).symm (S.χ j i z):=by
    intro z hz
    have he:1≤‖P.A z‖:=by change 1≤‖sideScaleChart (S.χ j i) hΛ0 z‖;rwa[sideScaleChart_norm]
    exact (hGo z he).trans (actual_scaled_patch_is_ordinary (S.χ j i) (T.χ j i) hΛ0 z)
  have hInv:∀z,1≤Λ*‖T.χ j i z‖→G.symm z=(S.χ j i).symm (T.χ j i z):=by
    intro z hz
    have he:1≤‖Q.A z‖:=by change 1≤‖sideScaleChart (T.χ j i) hΛ0 z‖;rwa[sideScaleChart_norm]
    exact (hGio z he).trans (actual_scaled_patch_is_ordinary (T.χ j i) (S.χ j i) hΛ0 z)
  have hLoc:∀z,‖S.χ j i z‖<r→BoundedLocalQC G z K:=by
    apply actual_fill_round_piece_local_bound P Q hr D.D D.regA _ G hG hGo hGc (V:={z | ‖S.χ j i z‖<r})
    · intro z hz hz'
      have hNorm:1<Λ*‖S.χ j i z‖:=by change 1<‖sideScaleChart (S.χ j i) hΛ0 z‖ at hz';rwa[sideScaleChart_norm] at hz'
      have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
      have hLoc:=actual_side_ordinary_chart_local_bound (S.hol j i hi) (T.hol j i hi) (hr'.trans hNorm) hz
      exact (hLoc.mono hK).congr (Filter.Eventually.of_forall fun x=>(actual_scaled_patch_is_ordinary (S.χ j i) (T.χ j i) hΛ0 x).symm)
    · intro k z hz
      exact (H k).qc z (hz.trans hr)
  exact ⟨⟨G,hOut,hInv,hLoc⟩,hG,hGi,hGc⟩

/-- The final actual round holes use their affine chart map, which
is conformal and maps the exact mark and terminal radius. -/
theorem actual_side_last_fill_step (hr:1<r)(hΛ:r≤Λ)(hK:2≤K)(j i:ℕ)(hi:i<p (l*j))
    (D:ActualRoundLocalMap (actual_side_last_round_atlas S (hr.le.trans hΛ) j i hi)
      (actual_side_last_round_atlas T (hr.le.trans hΛ) j i hi) K):
    ∃G:FilledPhysicalSideMap (S.χ j i) (T.χ j i) r Λ K,
      EqOn G.H D.D.H D.A.O∧EqOn G.H.symm D.D.I D.B.O∧
      ∀k:SideLastIndex p l j i,EqOn G.H (((actual_side_last_round_atlas T (hr.le.trans hΛ) j i hi).B k).symm∘
        ((actual_side_last_round_atlas S (hr.le.trans hΛ) j i hi).B k))
        {z:ℂ|‖(actual_side_last_round_atlas S (hr.le.trans hΛ) j i hi).B k z‖<1}:=by
  let P:=actual_side_last_round_atlas S (hr.le.trans hΛ) j i hi
  let Q:=actual_side_last_round_atlas T (hr.le.trans hΛ) j i hi
  let J:=fun k=>(P.B k).trans (Q.B k).symm
  have hm(k:SideLastIndex p l j i):MapsTo (J k) {z:ℂ|‖P.B k z‖<1} {z:ℂ|‖Q.B k z‖<1}:=by
    intro z hz;change ‖Q.B k ((Q.B k).symm (P.B k z))‖<1;simpa using hz
  have hmi(k:SideLastIndex p l j i):MapsTo (J k).symm {z:ℂ|‖Q.B k z‖<1} {z:ℂ|‖P.B k z‖<1}:=by
    intro z hz;change ‖P.B k ((P.B k).symm (Q.B k z))‖<1;simpa using hz
  obtain ⟨G,hG,hGi,hGo,hGio,hGc,_⟩:=actual_fill_round_piece_homeomorph P Q hr D.D D.regA D.regB D.colA D.colB
    J (fun _ _ _=>rfl) (fun _ _ _=>rfl) hm hmi
  have hΛ0:0<Λ:=zero_lt_one.trans (hr.trans_le hΛ)
  have hOut:∀z,1≤Λ*‖S.χ j i z‖→G z=(T.χ j i).symm (S.χ j i z):=by
    intro z hz
    have he:1≤‖P.A z‖:=by change 1≤‖sideScaleChart (S.χ j i) hΛ0 z‖;rwa[sideScaleChart_norm]
    exact (hGo z he).trans (actual_scaled_patch_is_ordinary (S.χ j i) (T.χ j i) hΛ0 z)
  have hInv:∀z,1≤Λ*‖T.χ j i z‖→G.symm z=(S.χ j i).symm (T.χ j i z):=by
    intro z hz
    have he:1≤‖Q.A z‖:=by change 1≤‖sideScaleChart (T.χ j i) hΛ0 z‖;rwa[sideScaleChart_norm]
    exact (hGio z he).trans (actual_scaled_patch_is_ordinary (T.χ j i) (S.χ j i) hΛ0 z)
  have hLoc:∀z,‖S.χ j i z‖<r→BoundedLocalQC G z K:=by
    apply actual_fill_round_piece_local_bound P Q hr D.D D.regA _ G hG hGo hGc (V:={z | ‖S.χ j i z‖<r})
    · intro z hz hz'
      have hNorm:1<Λ*‖S.χ j i z‖:=by change 1<‖sideScaleChart (S.χ j i) hΛ0 z‖ at hz';rwa[sideScaleChart_norm] at hz'
      have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
      have hLoc:=actual_side_ordinary_chart_local_bound (S.hol j i hi) (T.hol j i hi) (hr'.trans hNorm) hz
      exact (hLoc.mono hK).congr (Filter.Eventually.of_forall fun x=>(actual_scaled_patch_is_ordinary (S.χ j i) (T.χ j i) hΛ0 x).symm)
    · intro k z hz
      let A:=actual_side_normalizer_affine (actualSideMark d a (sideLastIndexVal k)) (S.ρ_pos j _ k.1.2)
      let B:=actual_side_normalizer_affine (actualSideMark d b (sideLastIndexVal k)) (T.ρ_pos j _ k.1.2)
      have h:=BoundedLocalQC.comp A.e.continuous.continuousAt (A.local z) (B.invlocal (A.e z))
      exact h.mono (by linarith)
  exact ⟨⟨G,hOut,hInv,hLoc⟩,hG,hGi,hGc⟩

end GeneralMultibrot.ActualB14PieceQc
