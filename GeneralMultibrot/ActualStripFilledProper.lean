/-
Private general-degree Multibrot. Compact-preimage proof of the
actual filled return: finite deck normalizes target strip to one
compact e-turn band, inverse continuity yields a compact annular
preimage; actual two-sided low filters ensure target near its compact
filled mark pulls back into a compact neighborhood of the source mark.
No presumed properness or global degree of the physical projection.
-/
module
public import GeneralMultibrot.ActualStripDeckDegree

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualAnnularInterpolationMap (normalizedLog_open)
open GeneralMultibrot.ActualNormalizedCollarReflection (integer_turn_iteration strip_add_deck_mem)
open GeneralMultibrot.ActualLogCollarCone (annular_period_int)
noncomputable section
namespace GeneralMultibrot.ActualStripFilledProper
set_option maxHeartbeats 1700000

/-- The actual preimage of every compact target subannulus set under
a true positive-deck strip equivalence is compact in the source
annulus. The exact target vertical coordinate need not be affine. -/
theorem actual_annular_compact_preimage {h k:ℝ}{T R A:ℂ→ℂ}{e:ℤ}(he:0<e)
    (hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    (hRm:MapsTo R (verticalStrip k) (verticalStrip h))
    (hRc:ContinuousOn R (verticalStrip k))
    (hRT:∀z∈verticalStrip h,R (T z)=z)(hTR:∀z∈verticalStrip k,T (R z)=z)
    (hPer:∀z∈verticalStrip h,T (z+I)=T z+(e:ℂ)*I)
    (hEq:∀z∈verticalStrip h,A (annularExp z)=annularExp (T z))
    {L:Set ℂ}(hL:IsCompact L)(hLA:L⊆roundAnnulus k):
    IsCompact (roundAnnulus h∩A ⁻¹' L):=by
  let M:=(Icc (0:ℝ) k ×ℂ Icc (0:ℝ) (e:ℝ))∩annularExp ⁻¹' L
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hExp:Continuous annularExp:=by unfold annularExp;fun_prop
  have hMc:IsCompact M:=(isCompact_Icc.reProdIm isCompact_Icc).inter_right (hL.isClosed.preimage hExp)
  have hMS:M⊆verticalStrip k:=by
    intro w hw
    have ht:=hLA hw.2
    change 1<‖annularExp w‖∧‖annularExp w‖<Real.exp (2*Real.pi*k) at ht
    rw [annular_exp_norm,Real.one_lt_exp_iff,Real.exp_lt_exp] at ht
    exact ⟨pos_of_mul_pos_right ht.1 Real.two_pi_pos.le,lt_of_mul_lt_mul_left ht.2 Real.two_pi_pos.le⟩
  have hImage:IsCompact ((annularExp ∘ R) '' M):=hMc.image_of_continuousOn
    (hExp.comp_continuousOn (hRc.mono hMS))
  have hEqM:(annularExp ∘ R) '' M=roundAnnulus h∩A ⁻¹' L:=by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨annularExp_maps (hRm (hMS hz)),?_⟩
      change A (annularExp (R z))∈L
      rw [hEq _ (hRm (hMS hz)),hTR _ (hMS hz)]
      exact hz.2
    · rintro ⟨hw,hwL⟩
      let z:=normalizedLog w
      have hz:z∈verticalStrip h:=normalizedLog_open hw
      have hzE:annularExp z=w:=annularExp_normalizedLog (norm_pos_iff.mp (zero_lt_one.trans hw.1))
      let n:ℤ:=-⌊(T z).im/(e:ℝ)⌋
      let u:=z+(n:ℂ)*I
      have hu:u∈verticalStrip h:=strip_add_deck_mem hz n
      have hTu:T u=T z+(n:ℂ)*(e:ℂ)*I:=integer_turn_iteration hPer hz n
      have him:(T u).im∈Icc (0:ℝ) (e:ℝ):=by
        have h₁:=Int.floor_le ((T z).im/(e:ℝ))
        have h₂:=Int.lt_floor_add_one ((T z).im/(e:ℝ))
        have h₁':(⌊(T z).im/(e:ℝ)⌋:ℝ)*(e:ℝ)≤(T z).im:=(le_div_iff₀ heR).mp h₁
        have h₂':(T z).im<((⌊(T z).im/(e:ℝ)⌋:ℝ)+1)*(e:ℝ):=(div_lt_iff₀ heR).mp h₂
        rw [hTu]
        simp [Complex.mul_im,Complex.mul_re,n]
        constructor <;> nlinarith
      have hTuM:T u∈M:=by
        refine ⟨⟨⟨(hTm hu).1.le,(hTm hu).2.le⟩,him⟩,?_⟩
        change annularExp (T u)∈L
        rw [hTu,show (n:ℂ)*(e:ℂ)*I=((n*e:ℤ):ℂ)*I by push_cast;ring,annular_period_int,
          ←hEq _ hz,hzE]
        exact hwL
      refine ⟨T u,hTuM,?_⟩
      change annularExp (R (T u))=w
      rw [hRT _ hu,show u=z+(n:ℂ)*I from rfl,annular_period_int,hzE]
  rw [←hEqM]
  exact hImage

/-- Actual compact-preimage property of the true filled disk map.
The target low filter and the inverse strip low estimate are both
required and genuinely used, not inferred from pointwise limits. -/
theorem actual_filled_compact_preimage
    {D D' C C':Set ℂ}{J J' G T R A:ℂ→ℂ}{h k:ℝ}{e:ℤ}
    (hDo:IsOpen D)(hDb:Bornology.IsBounded D)(hCc:IsCompact C)(hCD:C⊆D)
    (hC'c:IsCompact C')(hC'D':C'⊆D')
    (hG:ContinuousOn G D)(hGm:MapsTo G (D\C) (D'\C'))(hGC:MapsTo G C C')
    (hJd:ContinuousOn J (roundAnnulus h))(hJb:BijOn J (roundAnnulus h) (D\C))
    (hJ'd:DifferentiableOn ℂ J' (roundAnnulus k))(hJ'b:BijOn J' (roundAnnulus k) (D'\C'))
    (hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    (hRm:MapsTo R (verticalStrip k) (verticalStrip h))(hRc:ContinuousOn R (verticalStrip k))
    (hRT:∀z∈verticalStrip h,R (T z)=z)(hTR:∀z∈verticalStrip k,T (R z)=z)
    (he:0<e)(hPer:∀z∈verticalStrip h,T (z+I)=T z+(e:ℂ)*I)
    (hEq:∀z∈verticalStrip h,A (annularExp z)=annularExp (T z))
    (hRel:∀z∈verticalStrip h,G (J (annularExp z))=J' (annularExp (T z)))
    (hSrcLow:∀O∈𝓝ˢ C,∃ε>0,∀z∈verticalStrip h,z.re<ε→J (annularExp z)∈O)
    (hTgtOnto:∀t>0,∃O∈𝓝ˢ C',O∩(D'\C')⊆(J' ∘ annularExp) '' verticalStrip (min t k))
    (hRlow:∀ε>0,∃δ>0,∀z∈verticalStrip k,z.re<δ→(R z).re<ε)
    {L:Set ℂ}(hL:IsCompact L)(hLD':L⊆D'):
    IsCompact (D∩G ⁻¹' L):=by
  obtain ⟨W,hWo,hCW,hWD⟩:=hCc.exists_isOpen_closure_subset (hDo.mem_nhdsSet.mpr hCD)
  have hWc:IsCompact (closure W):=Metric.isCompact_of_isClosed_isBounded isClosed_closure (hDb.subset hWD)
  obtain ⟨ε,hε,hWL⟩:=hSrcLow W (hWo.mem_nhdsSet.mpr hCW)
  obtain ⟨δ,hδ,hRε⟩:=hRlow ε hε
  obtain ⟨O,hO,hOnto⟩:=hTgtOnto δ hδ
  obtain ⟨O',hO'o,hC'O',hO'O⟩:=mem_nhdsSet_iff_exists.mp hO
  have hNear:∀w∈D,G w∈O'→w∈closure W:=by
    intro w hw hGnear
    by_cases hwC:w∈C
    · exact subset_closure (hCW hwC)
    · have hwA:w∈D\C:=⟨hw,hwC⟩
      obtain ⟨u,hu,rfl⟩:=hJb.surjOn hwA
      obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
      have hImg:G (J (annularExp z))∈O∩(D'\C'):=⟨hO'O hGnear,hGm hwA⟩
      obtain ⟨v,hv,hve⟩:=hOnto hImg
      rw [hRel z hz] at hve
      have hvK:v∈verticalStrip k:=⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
      have heq:annularExp v=annularExp (T z):=
        hJ'b.injOn (annularExp_maps hvK) (annularExp_maps (hTm hz)) hve
      obtain ⟨n,hn⟩:=annularExp_eq_imp_deck heq
      have hRe:(T z).re=v.re:=by simpa [Complex.mul_re] using congrArg Complex.re hn
      have hTδ:(T z).re<δ:=hRe.trans_lt (hv.2.trans_le (min_le_left _ _))
      have hzε:z.re<ε:=by simpa only [hRT _ hz] using hRε (T z) (hTm hz) hTδ
      exact subset_closure (hWL z hz hzε)
  let L₀:=L\O'
  have hL₀:IsCompact L₀:=hL.diff hO'o
  have hL₀sub:L₀⊆D'\C':=fun w hw=>⟨hLD' hw.1,fun he=>hw.2 (hC'O' he)⟩
  let Jinv:=invFunOn J' (roundAnnulus k)
  have hJl:DifferentiableOn ℂ Jinv (D'\C'):=by
    have h:=DifferentiableOn.invFunOn hJ'd (GeneralMultibrot.CanonicalIdeal.round_annulus_open k) hJ'b.injOn
    rw [hJ'b.image_eq] at h
    exact h
  let L₁:=Jinv '' L₀
  have hL₁c:IsCompact L₁:=hL₀.image_of_continuousOn (hJl.continuousOn.mono hL₀sub)
  have hL₁sub:L₁⊆roundAnnulus k:=by
    rintro _ ⟨w,hw,rfl⟩
    exact hJ'b.surjOn.mapsTo_invFunOn (hL₀sub hw)
  let L₂:=roundAnnulus h∩A ⁻¹' L₁
  have hL₂c:IsCompact L₂:=actual_annular_compact_preimage he hTm hRm hRc hRT hTR hPer hEq hL₁c hL₁sub
  have hFarCmp:IsCompact (J '' L₂):=hL₂c.image_of_continuousOn (hJd.mono inter_subset_left)
  let M:=closure W∪J '' L₂
  have hMc:IsCompact M:=hWc.union hFarCmp
  have hMD:M⊆D:=union_subset hWD (by rintro _ ⟨w,hw,rfl⟩;exact (hJb.mapsTo hw.1).1)
  have hsub:D∩G ⁻¹' L⊆M:=by
    intro w hw
    by_cases hO':G w∈O'
    · exact Or.inl (hNear w hw.1 hO')
    · have hw₀:G w∈L₀:=⟨hw.2,hO'⟩
      have hwC:w∉C:=by intro he;exact (hL₀sub hw₀).2 (hGC he)
      obtain ⟨u,hu,rfl⟩:=hJb.surjOn ⟨hw.1,hwC⟩
      obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
      have heq:A (annularExp z)∈L₁:=by
        refine ⟨G (J (annularExp z)),hw₀,?_⟩
        rw [hRel z hz]
        exact (hJ'b.injOn.leftInvOn_invFunOn (annularExp_maps (hTm hz))).trans (hEq z hz).symm
      exact Or.inr ⟨annularExp z,⟨annularExp_maps hz,heq⟩,rfl⟩
  haveI:CompactSpace M:=isCompact_iff_compactSpace.mp hMc
  have hGc:Continuous (M.domRestrict G):=continuousOn_iff_continuous_domRestrict.mp (hG.mono hMD)
  have hPc:IsCompact ((M.domRestrict G) ⁻¹' L):=hL.preimage_continuous hGc
  have hPc':IsCompact ((↑) '' ((M.domRestrict G) ⁻¹' L):Set ℂ):=hPc.image continuous_subtype_val
  have hEqM:((↑) '' ((M.domRestrict G) ⁻¹' L):Set ℂ)=D∩G ⁻¹' L:=by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hMD v.2,hv⟩
    · intro hw
      exact ⟨⟨w,hsub hw⟩,hw.2,rfl⟩
  rwa [←hEqM]

/-- The actual relative compact-preimage theorem yields the genuine
proper map on the physical filled-domain subtypes. -/
theorem actual_proper_filled_subtype {D D':Set ℂ}{G:ℂ→ℂ}
    (hG:ContinuousOn G D)(hGm:MapsTo G D D')
    (hComp:∀L:Set ℂ,IsCompact L→L⊆D'→IsCompact (D∩G ⁻¹' L)):
    IsProperMap hGm.restrict:=by
  let f:D→D':=hGm.restrict
  change IsProperMap f
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨(continuousOn_iff_continuous_domRestrict.mp hG).subtype_mk _,?_⟩
  intro K hK
  let K':Set ℂ:=((↑):D'→ℂ) '' K
  have hKc:IsCompact K':=hK.image continuous_subtype_val
  have hKD:K'⊆D':=by rintro _ ⟨z,hz,rfl⟩;exact z.2
  have hc:=hComp K' hKc hKD
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq:((↑):D→ℂ) '' (f ⁻¹' K)=D∩G ⁻¹' K':=by
    ext z;constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2,f x,hx,rfl⟩
    · rintro ⟨hz,w,hw,he⟩
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      change f ⟨z,hz⟩∈K
      rw [show f ⟨z,hz⟩=w from Subtype.ext he.symm]
      exact hw
  rwa [hEq]

end GeneralMultibrot.ActualStripFilledProper
