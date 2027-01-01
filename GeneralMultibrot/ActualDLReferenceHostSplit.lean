/- Synchronized true physical reference tails. Compactness of the
selected filled material away from an actual marked divider permits
a common target first-hit ball. The matched source point lies in
the prescribed actual local inverse star, and the remaining two
connectors are literally related by the same return. No ray-angle
rounding or independent path choices. -/
module
public import GeneralMultibrot.ActualDLReferenceLocalizedArm
public import GeneralMultibrot.ActualRingBallArc

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 1900000

/-- Genuine open neighborhoods controlling two synchronized tails.
The source host contains each filled-material point other than the
divider. The source local star contains the divider and contains
all points near the selected source material whose return is near
the divider, by compactness and the exact single preimage. -/
theorem actual_reference_host_neighborhoods {M T U V D E:Set ℂ}
    (hM:IsCompact M)(hU:IsOpen U)(hV:IsOpen V)(hD:IsOpen D)(hE:IsOpen E)
    {a b:ℂ}(haD:a∈D)(haE:a∈E)(hb:b≠a)
    {F:ℂ→ℂ}(hF:Continuous F)(hFa:F a=a)
    (hFonly:∀z∈M,F z=a→z=a)
    (hMU:M\{a}⊆U)(hTV:T\{a}⊆V):
    ∃r>0,r<dist b a∧closedBall a r⊆E∧
      ∃Ws Wt:Set ℂ,IsOpen Ws∧IsOpen Wt∧M⊆Ws∧T⊆Wt∧
        (∀z∈Ws,r≤dist (F z) a→z∈U)∧
        (∀z∈Wt,r≤dist z a→z∈V)∧
        (∀z∈Ws,dist (F z) a≤r→z∈D):=by
  let B:=F '' (M\D)
  have hB:IsCompact B:=(hM.diff hD).image hF
  have haB:a∉B:=by
    rintro ⟨z,hz,hzF⟩
    exact hz.2 ((hFonly z hz.1 hzF).symm ▸ haD)
  obtain ⟨R,hR,hRE⟩:=Metric.isOpen_iff.mp (hE.inter hB.isClosed.isOpen_compl) a ⟨haE,haB⟩
  let r:=min R (dist b a)/2
  have hr:0<r:=half_pos (lt_min hR (dist_pos.mpr hb))
  have hrR:r<R:=((half_lt_self (lt_min hR (dist_pos.mpr hb))).trans_le (min_le_left _ _))
  have hrb:r<dist b a:=((half_lt_self (lt_min hR (dist_pos.mpr hb))).trans_le (min_le_right _ _))
  have hBall:closedBall a r⊆E∩Bᶜ:=fun z hz=>hRE ((mem_closedBall.mp hz).trans_lt hrR)
  let Ws:=(U∪F⁻¹'ball a r)∩(D∪F⁻¹'(closedBall a r)ᶜ)
  let Wt:=V∪ball a r
  have hWs:IsOpen Ws:=(hU.union (isOpen_ball.preimage hF)).inter
    (hD.union (isClosed_closedBall.isOpen_compl.preimage hF))
  have hWt:IsOpen Wt:=hV.union isOpen_ball
  refine ⟨r,hr,hrb,fun z hz=>(hBall hz).1,Ws,Wt,hWs,hWt,?_,?_,?_,?_,?_⟩
  · intro z hz
    constructor
    · by_cases he:z=a
      · subst z;exact Or.inr (by change F a∈ball a r;rw [hFa];exact mem_ball_self hr)
      · exact Or.inl (hMU ⟨hz,he⟩)
    · by_cases hd:z∈D
      · exact Or.inl hd
      · exact Or.inr (fun hh=>(hBall hh).2 ⟨z,⟨hz,hd⟩,rfl⟩)
  · intro z hz
    by_cases he:z=a
    · subst z;exact Or.inr (mem_ball_self hr)
    · exact Or.inl (hTV ⟨hz,he⟩)
  · intro z hz hh
    exact hz.1.resolve_right (not_lt.mpr hh)
  · intro z hz hh
    exact hz.resolve_right (not_lt.mpr hh)
  · intro z hz hh
    exact hz.2.resolve_right (not_not.mpr (mem_closedBall.mpr hh))

/-- First contact with a literal round divider neighborhood is the
same time for the two physically matched arms. Their prefixes lie
in the true two hosts and end in the two chosen local star disks.
The conclusion retains literal subpaths, not free homotopy. -/
theorem actual_reference_host_first_hit {U V D E Ws Wt:Set ℂ}{a p p':ℂ}
    {F:ℂ→ℂ}{r:ℝ}(hr:0<r)(hrb:r<dist p' a)(hE:closedBall a r⊆E)
    (hWs:∀z∈Ws,r≤dist (F z) a→z∈U)
    (hWt:∀z∈Wt,r≤dist z a→z∈V)
    (hD:∀z∈Ws,dist (F z) a≤r→z∈D)
    (Γ:Path p a)(Λ:Path p' a)
    (hPath:∀t:I,Γ t∈Ws∧Λ t∈Wt∧F (Γ t)=Λ t):
    ∃t:I,0<t∧t<1∧dist (Λ t) a=r∧Γ t∈D∧Λ t∈E∧
      (∀u:I,(Γ.subpath 0 t) u∈U∧(Λ.subpath 0 t) u∈V∧
        F ((Γ.subpath 0 t) u)=(Λ.subpath 0 t) u):=by
  let O:={z:ℂ|r<dist z a}
  have hO:IsOpen O:=isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have h0:Λ.extend 0∈O:=by simp [O,hrb]
  have h1:Λ.extend 1∉O:=by simp [O,not_lt.mpr hr.le]
  obtain ⟨T,hT,hT0,hTout,hTcl,hBefore⟩:=hO.exists_first_exit
    Λ.continuous_extend.continuousOn h0 ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩
  let t:I:=⟨T,hT⟩
  have hClose:closure O⊆{z:ℂ|r≤dist z a}:=
    closure_minimal (fun z hz=>(show r≤dist z a from le_of_lt hz)) (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hEq₀:dist (Λ.extend T) a=r:=le_antisymm (not_lt.mp hTout) (hClose hTcl)
  have hEq:dist (Λ t) a=r:=by rw [Path.extend_apply _ hT] at hEq₀;exact hEq₀
  have ht1:t<1:=lt_of_le_of_ne t.2.2 (fun he=>by rw [he,Λ.target,dist_self] at hEq;exact hr.ne' hEq.symm)
  have hPrior(u:I)(hu:u≤t):r≤dist (Λ u) a:=by
    rcases lt_or_eq_of_le hu with hlt|he
    · have h:=hBefore (u:ℝ) ⟨u.2.1,hlt⟩
      rw [Path.extend_apply _ u.2] at h
      exact le_of_lt h
    · rw [he,hEq]
  refine ⟨t,hT0,ht1,hEq,hD _ (hPath t).1 (by rw [(hPath t).2.2,hEq]),
    hE (mem_closedBall.mpr hEq.le),?_⟩
  intro u
  let v:=Icc.convexComb (0:I) t u
  have hv:v≤t:=by change (v:ℝ)≤(t:ℝ); simp [v,Icc.coe_convexComb,mul_le_of_le_one_left t.2.1 u.2.2]
  change Γ v∈U∧Λ v∈V∧F (Γ v)=Λ v
  exact ⟨hWs _ (hPath v).1 (by rw [(hPath v).2.2];exact hPrior v hv),
    hWt _ (hPath v).2.1 (hPrior v hv),(hPath v).2.2⟩

/-- Replace the two matched terminal arm segments by a straight
target connector in the prescribed actual local star and its
genuine inverse. All points are synchronized, including the
divider itself; the chosen first-hit prefixes are unchanged. -/
theorem actual_reference_host_star_connectors {D E:Set ℂ}
    {a p p':ℂ}{F g:ℂ→ℂ}{r:ℝ}(hr:0<r)(hE:closedBall a r⊆E)
    (hg:ContinuousOn g E)(hgD:MapsTo g E D)(hgF:∀z∈E,F (g z)=z)
    (hFinj:InjOn F D)(haD:a∈D)(hFa:F a=a)
    (Γ:Path p a)(Λ:Path p' a)(t:I)(ht:dist (Λ t) a=r)(htD:Γ t∈D)
    (hMatch:∀u:I,F (Γ u)=Λ u):
    ∃γ:Path (Γ t) a,∃lpath:Path (Λ t) a,
      lpath=Path.segment (Λ t) a∧
      (∀u:I,γ u∈D∧lpath u∈E∧F (γ u)=lpath u)∧
      (∀u:I,F (((Γ.subpath 0 t).trans γ) u)=((Λ.subpath 0 t).trans lpath) u):=by
  let lpath:=Path.segment (Λ t) a
  have hlpath(u:I):lpath u∈closedBall a r:=by
    apply (convex_closedBall a r).segment_subset (mem_closedBall.mpr ht.le) (mem_closedBall_self hr.le)
    rw [← Path.range_segment]
    exact ⟨u,rfl⟩
  have htE:Λ t∈E:=hE (mem_closedBall.mpr ht.le)
  have hg₀:g (Λ t)=Γ t:=hFinj (hgD htE) htD ((hgF _ htE).trans (hMatch t).symm)
  have hg₁:g a=a:=hFinj (hgD (hE (mem_closedBall_self hr.le))) haD ((hgF _ (hE (mem_closedBall_self hr.le))).trans hFa.symm)
  let γ:Path (Γ t) a:=
    {toFun:=fun u=>g (lpath u)
     continuous_toFun:=hg.comp_continuous lpath.continuous (fun u=>hE (hlpath u))
     source':=by simpa [lpath] using hg₀
     target':=by simpa [lpath] using hg₁}
  refine ⟨γ,lpath,rfl,fun u=>⟨hgD (hE (hlpath u)),hE (hlpath u),hgF _ (hE (hlpath u))⟩,?_⟩
  intro u
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · change F (Γ (Icc.convexComb 0 t _))=Λ (Icc.convexComb 0 t _)
    exact hMatch _
  · exact hgF _ (hE (hlpath _))

end GeneralMultibrot.ActualDLReferenceRayArm
