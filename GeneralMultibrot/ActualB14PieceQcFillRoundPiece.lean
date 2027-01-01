/-  Fill one genuine round-chart piece by its ACTUAL child disk
comparisons. The cover is the open piece, exterior, and finitely
many child interiors. The open collar overlap identities are exact;
this is not composition of the dilatations through the tower. -/
module
public import GeneralMultibrot.ActualB14PieceQcOpenCoverSewing
public import GeneralMultibrot.ActualB14PieceQcRoundRelativeMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5200000
variable {ι:Type*}[Fintype ι]{r K:ℝ}(P Q:RoundAtlas ι r)

def fillRoundCover (P:RoundAtlas ι r):Option (Option ι)→Set ℂ
  | none => {z|1<‖P.A z‖}
  | some none => pieDomain P.A P.B r
  | some (some i) => {z|‖P.B i z‖<1}

def fillRoundMap (P Q:RoundAtlas ι r) {A B:Region (ι:=Option ι) r}(D:RelativeMap A B K)(J:ι→ℂ≃ₜℂ):Option (Option ι)→ℂ→ℂ
  | none => patchOuter P Q
  | some none => D.H
  | some (some i) => J i

theorem actual_fillRoundCover_all (hr:1<r): (⋃i,fillRoundCover P i)=univ:=by
  ext z
  simp only[mem_iUnion,mem_univ,iff_true]
  by_cases hA:1<‖P.A z‖
  · exact ⟨none,hA⟩
  by_cases hB:∃i,‖P.B i z‖<1
  · obtain ⟨i,hi⟩:=hB;exact ⟨some (some i),hi⟩
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  exact ⟨some none,⟨(le_of_not_gt hA).trans_lt hr,fun i=>hr'.trans_le (le_of_not_gt (fun hi=>hB ⟨i,hi⟩))⟩⟩

/-- Exact low-half collar maps supplied by a relative comparison
are the actual unwrapped outer and inner chart formulas. -/
theorem actual_fillRound_outer_overlap {A B:Region (ι:=Option ι) r}(D:RelativeMap A B K)
    (hφ:A.φ=pieCollar P.A P.B)(hψ:B.φ=pieCollar Q.A Q.B)(hr:1<r)
    {z:ℂ}(hz:z∈pieDomain P.A P.B r)(hA:1≤‖P.A z‖):D.H z=patchOuter P Q z:=by
  have hp:0<‖P.A z‖:=zero_lt_one.trans_le hA
  have h1:1/r<‖(P.A z)⁻¹‖:=by
    rw[norm_inv,one_div];exact (inv_lt_inv₀ (zero_lt_one.trans hr) hp).2 hz.1
  have h2:‖(P.A z)⁻¹‖≤1:=by rw[norm_inv];exact (inv_le_one₀ hp).2 hA
  have h:=D.collarH none (P.A z)⁻¹ h1 h2
  rw[hφ,hψ] at h
  change D.H (P.A.symm ((P.A z)⁻¹)⁻¹)=Q.A.symm ((P.A z)⁻¹)⁻¹ at h
  simpa [patchOuter] using h

theorem actual_fillRound_inner_overlap {A B:Region (ι:=Option ι) r}(D:RelativeMap A B K)
    (hφ:A.φ=pieCollar P.A P.B)(hψ:B.φ=pieCollar Q.A Q.B)
    {z:ℂ}(hz:z∈pieDomain P.A P.B r){i:ι}(hi:‖P.B i z‖≤1):D.H z=patchInner P Q i z:=by
  have h:=D.collarH (some i) (P.B i z) (hz.2 i) hi
  rw[hφ,hψ] at h
  change D.H ((P.B i).symm (P.B i z))=(Q.B i).symm (P.B i z) at h
  simpa [patchInner] using h

/-- All three types of overlap, including disjoint children, are
resolved on actual physical charts. -/
theorem actual_fillRound_agree (hr:1<r){A B:Region (ι:=Option ι) r}(D:RelativeMap A B K)
    (hφ:A.φ=pieCollar P.A P.B)(hψ:B.φ=pieCollar Q.A Q.B)
    (J:ι→ℂ≃ₜℂ)(hJ:∀i z,1/r<‖P.B i z‖→J i z=patchInner P Q i z):
    ∀i j,EqOn (fillRoundMap P Q D J i) (fillRoundMap P Q D J j) (fillRoundCover P i∩fillRoundCover P j):=by
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  intro i j z hz
  rcases i with _ | (_|i) <;> rcases j with _ | (_|j)
  · rfl
  · exact (actual_fillRound_outer_overlap P Q D hφ hψ hr hz.2 hz.1.le).symm
  · exact False.elim ((not_lt_of_ge ((P.nest j z (hz.2.trans hr)).trans hr'.le)) hz.1)
  · exact actual_fillRound_outer_overlap P Q D hφ hψ hr hz.1 hz.2.le
  · rfl
  · exact (actual_fillRound_inner_overlap P Q D hφ hψ hz.1 hz.2.le).trans (hJ j z (hz.1.2 j)).symm
  · exact False.elim ((not_lt_of_ge ((P.nest i z (hz.1.trans hr)).trans hr'.le)) hz.2)
  · exact (hJ i z (hz.2.2 i)).trans (actual_fillRound_inner_overlap P Q D hφ hψ hz.2 hz.1.le).symm
  · by_cases he:i=j
    · subst j;rfl
    · exact False.elim ((not_lt_of_ge (P.sib i j he z (hz.1.trans hr))) (hz.2.trans hr))

/-- Assemble an actual homeomorphism of the plane from a genuine
relative map D and actual child homeomorphisms which already have
the physical chart formula on their exterior collars. The new map
retains D throughout its whole specified open region. -/
theorem actual_fill_round_piece_homeomorph (hr:1<r)
    {A B:Region (ι:=Option ι) r}(D:RelativeMap A B K)
    (hA:A.O=pieDomain P.A P.B r)(hB:B.O=pieDomain Q.A Q.B r)
    (hφ:A.φ=pieCollar P.A P.B)(hψ:B.φ=pieCollar Q.A Q.B)
    (J:ι→ℂ≃ₜℂ)
    (hJ:∀i z,1/r<‖P.B i z‖→J i z=patchInner P Q i z)
    (hJi:∀i z,1/r<‖Q.B i z‖→(J i).symm z=patchInner Q P i z)
    (hJm:∀i,MapsTo (J i) {z:ℂ|‖P.B i z‖<1} {z:ℂ|‖Q.B i z‖<1})
    (hJim:∀i,MapsTo (J i).symm {z:ℂ|‖Q.B i z‖<1} {z:ℂ|‖P.B i z‖<1}):
    ∃H:ℂ≃ₜℂ,
      EqOn H D.H A.O∧EqOn H.symm D.I B.O∧
      (∀z,1≤‖P.A z‖→H z=patchOuter P Q z)∧
      (∀z,1≤‖Q.A z‖→H.symm z=patchOuter Q P z)∧
      (∀i,EqOn H (J i) {z:ℂ|‖P.B i z‖<1})∧
      (∀i,EqOn H.symm (J i).symm {z:ℂ|‖Q.B i z‖<1}):=by
  let V:=fillRoundCover P
  let W:=fillRoundCover Q
  let f:=fillRoundMap P Q D J
  let g:=fillRoundMap Q P D.symm (fun i=>(J i).symm)
  have hv:∀i,IsOpen (V i):=by
    rintro (_|(_|i))
    · exact isOpen_lt continuous_const P.A.continuous.norm
    · rw[show V (some none)=A.O from hA.symm];exact A.opn
    · exact isOpen_lt (P.B i).continuous.norm continuous_const
  have hw:∀i,IsOpen (W i):=by
    rintro (_|(_|i))
    · exact isOpen_lt continuous_const Q.A.continuous.norm
    · rw[show W (some none)=B.O from hB.symm];exact B.opn
    · exact isOpen_lt (Q.B i).continuous.norm continuous_const
  have hf:∀i,ContinuousOn (f i) (V i):=by
    rintro (_|(_|i))
    · exact (Q.A.symm.continuous.comp P.A.continuous).continuousOn
    · rw[show V (some none)=A.O from hA.symm];exact D.hH
    · exact (J i).continuous.continuousOn
  have hg:∀i,ContinuousOn (g i) (W i):=by
    rintro (_|(_|i))
    · exact (P.A.symm.continuous.comp Q.A.continuous).continuousOn
    · rw[show W (some none)=B.O from hB.symm];exact D.hI
    · exact (J i).symm.continuous.continuousOn
  have hfm:∀i,MapsTo (f i) (V i) (W i):=by
    rintro (_|(_|i))
    · intro z hz;simpa [V,W,f,fillRoundCover,fillRoundMap,patchOuter] using hz
    · rw[show V (some none)=A.O from hA.symm,show W (some none)=B.O from hB.symm];exact D.mH
    · exact hJm i
  have hgm:∀i,MapsTo (g i) (W i) (V i):=by
    rintro (_|(_|i))
    · intro z hz;simpa [V,W,g,fillRoundCover,fillRoundMap,patchOuter] using hz
    · rw[show V (some none)=A.O from hA.symm,show W (some none)=B.O from hB.symm];exact D.mI
    · exact hJim i
  have hgf:∀i,∀z∈V i,g i (f i z)=z:=by
    rintro (_|(_|i)) z hz
    · simp [f,g,fillRoundMap,patchOuter]
    · exact D.invH z (hA.symm ▸ hz)
    · exact (J i).symm_apply_apply z
  have hfg:∀i,∀z∈W i,f i (g i z)=z:=by
    rintro (_|(_|i)) z hz
    · simp [f,g,fillRoundMap,patchOuter]
    · exact D.invI z (hB.symm ▸ hz)
    · exact (J i).apply_symm_apply z
  obtain ⟨H,hF,hG⟩:=actual_open_cover_homeomorph_sewing V W hv hw (actual_fillRoundCover_all P hr)
    (actual_fillRoundCover_all Q hr) f g hf hg hfm hgm hgf hfg
    (actual_fillRound_agree P Q hr D hφ hψ J hJ) (actual_fillRound_agree Q P hr D.symm hψ hφ _ hJi)
  have hCore:EqOn H D.H A.O:=fun z hz=>hF (some none) (by rw[hA] at hz;exact hz)
  have hCore':EqOn H.symm D.I B.O:=fun z hz=>hG (some none) (by rw[hB] at hz;exact hz)
  have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  have hboundary:(∀z,1≤‖P.A z‖→H z=patchOuter P Q z):=by
    intro z hz
    by_cases he:1<‖P.A z‖
    · exact hF none he
    · have hEq:‖P.A z‖=1:=le_antisymm (le_of_not_gt he) hz
      have hV:z∈pieDomain P.A P.B r:=⟨by rw[hEq];exact hr,fun i=>by
        by_contra hb
        have hh:=P.nest i z ((le_of_not_gt hb).trans_lt (hr'.trans hr))
        rw[hEq] at hh;linarith⟩
      exact (hCore (hA.symm ▸ hV)).trans (actual_fillRound_outer_overlap P Q D hφ hψ hr hV hz)
  have hboundary':(∀z,1≤‖Q.A z‖→H.symm z=patchOuter Q P z):=by
    intro z hz
    by_cases he:1<‖Q.A z‖
    · exact hG none he
    · have hEq:‖Q.A z‖=1:=le_antisymm (le_of_not_gt he) hz
      have hV:z∈pieDomain Q.A Q.B r:=⟨by rw[hEq];exact hr,fun i=>by
        by_contra hb
        have hh:=Q.nest i z ((le_of_not_gt hb).trans_lt (hr'.trans hr))
        rw[hEq] at hh;linarith⟩
      exact (hCore' (hB.symm ▸ hV)).trans (actual_fillRound_outer_overlap Q P D.symm hψ hφ hr hV hz)
  exact ⟨H,hCore,hCore',hboundary,hboundary',fun i z hz=>hF (some (some i)) hz,
    fun i z hz=>hG (some (some i)) hz⟩

end GeneralMultibrot.ActualB14PieceQc
