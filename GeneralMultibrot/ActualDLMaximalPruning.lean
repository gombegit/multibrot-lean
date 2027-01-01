/-
Actual maximal deleted ray sectors and persistence of the one-point
attachment property under full continuum pruning. Maximality is
selected by the true angular widths (finite above every positive
cutoff), not by a presumed finite graph or local connectivity.
-/
module
public import GeneralMultibrot.ActualDLPhysicalSectorWidth
public import GeneralMultibrot.ActualNestedRawStripMarks
public import GeneralMultibrot.ActualDLActualTree
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLPhysicalSectorWidth
open GeneralMultibrot.ActualDLDisjointAttachmentSectors
open GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
namespace GeneralMultibrot.ActualDLMaximalPruning
set_option maxHeartbeats 2000000

structure RaySector {d:ℕ}(hd:2≤d)(c:ℂ) where
  x:ℂ
  A:ℝ
  B:ℝ
  AB:A<B
  B1:B<A+1
  Al:A∈landingAngles d hd c x
  Bl:B∈landingAngles d hd c x

namespace RaySector
variable {d:ℕ}{hd:2≤d}{c:ℂ}
def reg (R:RaySector hd c):Set ℂ:=inside hd c R.x R.A R.B
def width (R:RaySector hd c):ℝ:=R.B-R.A
theorem width_pos (R:RaySector hd c):0<R.width:=sub_pos.2 R.AB
theorem x_not_mem (R:RaySector hd c):R.x∉R.reg:=by
  intro h
  have hx:R.x∉cut hd c R.x R.A R.B:=connectedComponentIn_subset _ _ h
  exact hx (Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
def opp (R:RaySector hd c):RaySector hd c:=
  ⟨R.x,R.B,R.A+1,R.B1,by linarith[R.AB],R.Bl,by simpa only[Int.cast_one] using landingAngles_add_int R.Al (1:ℤ)⟩
theorem opp_eq (hc:c∈multibrotSet d)(R:RaySector hd c):R.opp.reg=(closure R.reg)ᶜ:=
  opposite_sector_compl_closure hd hc R.AB R.B1 R.Al R.Bl
theorem closed_filled (hc:c∈multibrotSet d)(R:RaySector hd c):
    closure R.reg∩filledJuliaSet d c=(R.reg∩filledJuliaSet d c)∪{R.x}:=
  actual_closed_filled_sector hd hc R.AB R.B1 R.Al R.Bl
theorem width_mono (hc:c∈multibrotSet d){R S:RaySector hd c}(h:R.reg⊆S.reg):
    R.width≤S.width∧(R.width=S.width→R.reg=S.reg):=
  actual_nested_sector_angular_width hd hc S.AB S.B1 R.AB R.B1 S.Al S.Bl R.Al R.Bl h
end RaySector

/-- Full outside attachment property for a true compact obstacle. -/
def Attached {d:ℕ}(hd:2≤d)(c:ℂ)(E:Set ℂ):Prop:=
  ∀z∈filledJuliaSet d c\E,∃R:RaySector hd c,R.x∈E∧z∈R.reg∧Disjoint E R.reg∧closure R.reg∩E={R.x}

/-- For arbitrary genuine countable or uncountable cut families
whose width values above every threshold are finite, every point
deleted from a connected E lies in a maximal removed sector,
whose actual physical vertex is retained. -/
theorem actual_maximal_removed_sector {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {E:Set ℂ}(hE:IsPreconnected E)(hEG:E⊆filledJuliaSet d c)
    {ι:Type*}(R:ι→RaySector hd c)
    (hFinite:∀ε>0,{r:ℝ|∃j:ι,r=(R j).width∧ε≤r}.Finite)
    {e:ℂ}(he:e∈E)(heOut:∀j:ι,e∉(R j).reg):
    let T:=E\⋃j:ι,(R j).reg
    ∀z∈E\T,∃j:ι,(R j).x∈T∧z∈(R j).reg∧Disjoint T (R j).reg∧closure (R j).reg∩T={(R j).x}:=by
  classical
  let T:=E\⋃j:ι,(R j).reg
  have heT:e∈T:=⟨he,fun h=>by obtain ⟨j,hj⟩:=mem_iUnion.1 h;exact heOut j hj⟩
  change ∀z∈E\T,∃j:ι,(R j).x∈T∧z∈(R j).reg∧Disjoint T (R j).reg∧closure (R j).reg∩T={(R j).x}
  intro z hz
  obtain ⟨j₀,hj₀⟩:=mem_iUnion.1 (by
    by_contra h;exact hz.2 ⟨hz.1,h⟩ : z∈⋃j:ι,(R j).reg)
  let W: Set ℝ:={w|∃j:ι,z∈(R j).reg∧w=(R j).width∧(R j₀).width≤w}
  have hWf:W.Finite:=(hFinite _ (R j₀).width_pos).subset (fun _ ⟨j,_,h,h'⟩=>⟨j,h,h'⟩)
  obtain ⟨w,⟨j,hzj,hw,hw0⟩,hMax⟩:=hWf.isCompact.exists_isGreatest ⟨(R j₀).width,j₀,hj₀,rfl,le_rfl⟩
  let S:=R j
  have hMax':∀k:ι,z∈(R k).reg→(R k).width≤S.width:=by
    intro k hk
    by_cases h:(R j₀).width≤(R k).width
    · have hmem:(R k).width∈W:=⟨k,hk,rfl,h⟩
      exact hw ▸ hMax hmem
    · exact (lt_of_not_ge h).le.trans (hw ▸ hw0)
  have hxE:S.x∈E:=by
    by_contra hx
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 S.x):=by simp only[physicalStrip_eq_angle_ray];exact S.Al
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,S.B)) (𝓝[>] 0) (𝓝 S.x):=by simp only[physicalStrip_eq_angle_ray];exact S.Bl
    have hLine:=actual_closed_pair_line hd hc hAL hBL
    have hCut:E⊆(cut hd c S.x S.A S.B)ᶜ:=by
      intro v hv h
      have hvx:v=S.x:=mem_singleton_iff.1 (hLine.2 ▸ (show v∈filledJuliaSet d c∩cut hd c S.x S.A S.B from ⟨hEG hv,h⟩))
      exact hx (hvx ▸ hv)
    have hEq:S.reg=connectedComponentIn (cut hd c S.x S.A S.B)ᶜ z:=connectedComponentIn_eq hzj
    have hh:E⊆S.reg:=hEq.symm ▸ hE.subset_connectedComponentIn hz.1 hCut
    exact heOut j (hh he)
  have hxOut:∀k:ι,S.x∉(R k).reg:=by
    intro k hk
    let V:=R k
    have hne:S.x≠V.x:=fun h=>V.x_not_mem (h ▸ hk)
    have hyOut:V.x∉S.reg:=by
      intro hy
      have heS:e∉closure S.reg:=by
        intro h
        have h':e∈closure S.reg∩filledJuliaSet d c:=⟨h,hEG he⟩
        rw[S.closed_filled hc] at h'
        exact h'.elim (fun h=>heOut j h.1) (fun h=>heOut k ((mem_singleton_iff.1 h).symm ▸ hk))
      have heV:e∉closure V.reg:=by
        intro h
        have h':e∈closure V.reg∩filledJuliaSet d c:=⟨h,hEG he⟩
        rw[V.closed_filled hc] at h'
        exact h'.elim (fun h=>heOut k h.1) (fun h=>heOut j ((mem_singleton_iff.1 h).symm ▸ hy))
      have hD:Disjoint S.opp.reg V.opp.reg:=actual_disjoint_open_sectors_at_distinct_vertices hd hc hne
        S.opp.AB S.opp.B1 V.opp.AB V.opp.B1 S.opp.Al S.opp.Bl V.opp.Al V.opp.Bl
        (fun h=>by change V.x∈S.opp.reg at h;rw[S.opp_eq hc] at h;exact h (subset_closure hy))
        (fun h=>by change S.x∈V.opp.reg at h;rw[V.opp_eq hc] at h;exact h (subset_closure hk))
      have hES:e∈S.opp.reg:=by rw[S.opp_eq hc];exact heS
      have hEV:e∈V.opp.reg:=by rw[V.opp_eq hc];exact heV
      exact disjoint_left.1 hD hES hEV
    have hSub:S.reg⊆V.reg:=actual_nested_characteristic_sectors hd hc V.AB V.B1 S.AB S.B1
      V.Al V.Bl S.Al S.Bl hk hyOut
    have hSize:=RaySector.width_mono hc hSub
    have hEq:S.width=V.width:=le_antisymm hSize.1 (hMax' k (hSub hzj))
    exact S.x_not_mem (hSize.2 hEq |>.symm ▸ hk)
  have hxT:S.x∈T:=⟨hxE,fun h=>by obtain ⟨k,hk⟩:=mem_iUnion.1 h;exact hxOut k hk⟩
  have hDis:Disjoint T S.reg:=disjoint_left.2 (fun v hv hvS=>hv.2 (mem_iUnion.2 ⟨j,hvS⟩))
  have hClose:closure S.reg∩T={S.x}:=by
    ext v;constructor
    · rintro ⟨hv,hvT⟩
      have h:v∈closure S.reg∩filledJuliaSet d c:=⟨hv,hEG hvT.1⟩
      rw[S.closed_filled hc] at h
      exact h.elim (fun h=>(disjoint_left.1 hDis hvT h.1).elim) id
    · intro h;have he:v=S.x:=mem_singleton_iff.1 h;subst v
      have h:S.x∈closure S.reg∩filledJuliaSet d c:=(S.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
      exact ⟨h.1,hxT⟩
  exact ⟨j,hxT,hzj,hDis,hClose⟩

/-- An actual coarse attached-sector continuum remains an actual
one-point attached-sector continuum after countably many depth
prunings of this type. -/
theorem actual_pruning_preserves_attached_sectors {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {E:Set ℂ}(hE:IsPreconnected E)(hEG:E⊆filledJuliaSet d c)(hAtt:Attached hd c E)
    {ι:Type*}(R:ι→RaySector hd c)(hFinite:∀ε>0,{r:ℝ|∃j:ι,r=(R j).width∧ε≤r}.Finite)
    {e:ℂ}(he:e∈E)(heOut:∀j:ι,e∉(R j).reg):
    Attached hd c (E\⋃j:ι,(R j).reg):=by
  let T:=E\⋃j:ι,(R j).reg
  intro z hz
  by_cases hzE:z∈E
  · obtain ⟨j,hx,hzj,hDis,hCl⟩:=actual_maximal_removed_sector hc hE hEG R hFinite he heOut z ⟨hzE,hz.2⟩
    exact ⟨R j,hx,hzj,hDis,hCl⟩
  · obtain ⟨S,hxE,hzS,hDis,hCl⟩:=hAtt z ⟨hz.1,hzE⟩
    by_cases hxT:S.x∈T
    · refine ⟨S,hxT,hzS,hDis.mono (show T⊆E from fun _ h=>h.1) subset_rfl,?_⟩
      ext v;constructor
      · rintro ⟨hv,hvT⟩
        exact hCl ▸ (show v∈closure S.reg∩E from ⟨hv,hvT.1⟩)
      · intro hv;have he:v=S.x:=mem_singleton_iff.1 hv;subst v
        exact ⟨(hCl.symm ▸ mem_singleton S.x).1,hxT⟩
    · obtain ⟨j,hx,hxS,hD,hC⟩:=actual_maximal_removed_sector hc hE hEG R hFinite he heOut S.x ⟨hxE,hxT⟩
      have hSub:S.reg⊆(R j).reg:=actual_nested_characteristic_sectors hd hc (R j).AB (R j).B1 S.AB S.B1
        (R j).Al (R j).Bl S.Al S.Bl hxS (fun h=>disjoint_left.1 hDis hx.1 h)
      exact ⟨R j,hx,hSub hzS,hD,hC⟩

end GeneralMultibrot.ActualDLMaximalPruning
