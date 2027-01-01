/- A genuine half-reference in the whole selected old annular
host, ending at the actual star center, is lifted to the SAME
selected star section. The exact low mark is obtained by the
actual annular inclusion; no whole-arc deck shift is performed.
-/
module
public import GeneralMultibrot.ActualDLReferenceProperStarCorners
public import GeneralMultibrot.ActualDLH4HostReferenceTail
@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "J" => Ioo (0:ℝ) 1

theorem actual_H4_selected_star_half_lift {Y W Z K:Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (A:AF W (𝓝ˢ K) P h)(B:AF Y N Q k)
    (hW:IsOpen W)(hWK:W⊆Kᶜ)(hK:IsCompact K)
    {φ θ:ℂ→ℂ}(Ext:ExteriorPair K φ θ)(R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (E:EndTransport P Q id h k)
    (hZ:IsOpen Z){L:ℂ→ℂ}(Lc:ContinuousOn L Z)(Lm:MapsTo L Z (S k))(Lp:∀z∈Z,Q (L z)=z)
    {p β:ℂ}(hp:p∈K)(hβ:β∈Z)(Γ:Path p β)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈W)
    (hCorner:∀z∈Z∩W,L z∈E.T '' S h):
    ∃α:ProperIdealPath k 0 (L β).im univ univ,
      α.path 1=L β∧(∀t∈Ioo (0:I) 1,Q (α.path t)=Γ t)∧
      ∃x:ℝ,(α.path 0).re=E.k x∧
        Tendsto (θ∘Γ.extend) (𝓝[>] 0) (𝓝 (R.axisPhase x)):=by
  obtain ⟨q,hq,hPhase⟩:=actual_completed_gap_start_phase Ext hK Γ hp (fun t ht=>hWK (hΓ t ht))
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere hq
  have Γm:MapsTo Γ.extend J W:=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hΓ _ ht
  obtain ⟨ζ,ζc,ζm,ζP,ζL⟩:=actual_fine_gap_lift_from_ordinary_mark Ext hW hWK A R x
    Γ.continuous_extend.continuousOn Γm (hx.symm ▸ hPhase)
  have hΓ1:Tendsto Γ.extend (𝓝[<] (1:ℝ)) (𝓝 β):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  obtain ⟨r,hr,hTail⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (hΓ1.eventually (hZ.mem_nhds hβ))
  let a:=max r 0
  have ha:0≤a:=le_max_right _ _
  have ha1:a<1:=max_lt hr zero_lt_one
  let t₀:ℝ:=(a+1)/2
  have ht₀:t₀∈Ioo a 1:=by dsimp [t₀];constructor <;> linarith
  have hJ:Ioo a 1⊆J:=fun t ht=>⟨ha.trans_lt ht.1,ht.2⟩
  have hDZ:MapsTo Γ.extend (Ioo a 1) Z:=fun t ht=>hTail ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  obtain ⟨v,hv,hvEq⟩:=hCorner _ ⟨hDZ ht₀,Γm (hJ ht₀)⟩
  have hP:v∈S h∧P v=Γ.extend t₀:=by
    refine ⟨hv,?_⟩
    have he:=E.c _ hv
    rw [hvEq,Lp _ (hDZ ht₀),id_eq] at he
    exact he.symm
  obtain ⟨m,hm⟩:=hFib _ (ζm (hJ ht₀)) _ hv ((ζP _ (hJ ht₀)).trans hP.2.symm)
  let ξ:ℝ→ℂ:=fun t=>ζ t+(m:ℂ)
  have ξc:ContinuousOn ξ J:=ζc.add continuousOn_const
  have ξm:MapsTo ξ J (S h):=fun t ht=>add_mem (ζm ht) m
  have ξP:∀t∈J,P (ξ t)=Γ.extend t:=fun t ht=>(A.per (ζm ht) m).trans (ζP _ ht)
  have ξ0:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S h] (↑(x+(m:ℝ)):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (ζL.mono_right nhdsWithin_le_nhds).add_const (m:ℂ)
    · exact (show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈J from Ioo_mem_nhdsGT one_pos).mono ξm
  let η:=E.T∘ξ
  have ηc:ContinuousOn η J:=E.d.continuousOn.comp ξc ξm
  have ηm:MapsTo η J (S k):=E.m.comp ξm
  have ηP:∀t∈J,Q (η t)=Γ.extend t:=fun t ht=>(E.c _ (ξm ht)).trans (ξP _ ht)
  have η0:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 (E.k (x+m):ℂ)):=(E.low _).comp ξ0
  have hEq:∀t∈Ioo a 1,η t=L (Γ.extend t):=
    B.uniq isPreconnected_Ioo (ηc.mono hJ) (Lc.comp Γ.continuous_extend.continuousOn hDZ)
      (ηm.mono_left hJ) (fun t ht=>(ηP t (hJ ht)).trans (Lp _ (hDZ ht)).symm)
      ht₀ (by change E.T (ζ t₀+(m:ℂ))=L (Γ.extend t₀);rw [←hm,hvEq])
  have η1:Tendsto η (𝓝[<] (1:ℝ)) (𝓝 (L β)):=
    ((Lc.continuousAt (hZ.mem_nhds hβ)).tendsto.comp hΓ1).congr'
      ((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo a 1 from Ioo_mem_nhdsLT ha1).mono fun t ht=>(hEq t ht).symm)
  let α₀:=Path.ofContinuousOnIoo one_pos ηc η0 η1
  have hα(t:I)(ht:t∈Ioo (0:I) 1):α₀ t=η (t:ℝ):=by
    have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos ηc η0 η1 ht
    simpa [α₀,AffineMap.lineMap_apply_ring] using he
  let α:ProperIdealPath k 0 (L β).im univ univ:=
    ⟨α₀.toContinuousMap,fun t ht=>by change α₀ t∈S k;rw [hα t ht];exact ηm ht,
      ⟨trivial,by simp [α₀.source]⟩,⟨trivial,by simp [α₀.target]⟩⟩
  refine ⟨α,α₀.target,?_,x+m,?_,?_⟩
  · intro t ht
    change Q (α₀ t)=Γ t
    rw [hα t ht,ηP _ ht,Path.extend_apply _ t.2]
  · change (α₀ 0).re=_
    rw [α₀.source];simp
  · have he:R.axisPhase x=R.axisPhase (x+m):=R.axisPhase_fibers.mpr ⟨m,rfl⟩
    exact (he ▸ (hx.symm ▸ hPhase))
end GeneralMultibrot.ActualDLRealAttachment
