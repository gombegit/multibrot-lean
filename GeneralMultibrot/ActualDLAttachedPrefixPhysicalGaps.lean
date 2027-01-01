/-
Private general-degree Multibrot H4′.
Actual flower-trivial gap certificates use literal proper fine
strip paths, exact projected old lift, and genuine fine low collar.
The attached-prefix theorem does not assume a separate collar-label
axiom for gaps or a finite contact count.
-/
module
public import GeneralMultibrot.ActualDLIdealFirstFineGap

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum (ProperIdealPath)
noncomputable section
namespace GeneralMultibrot.ActualDLAttachedPrefixLabels
set_option maxHeartbeats 2000000

/-- Literal actual flower-trivial gap in the genuine fine strip.
The ambient original lift may have no physical ideal start;
the exact projection is only specified at positive interior times. -/
structure PhysicalLowerGap {X Y:Type*}[TopologicalSpace Y]
    (p:X→Y)(O:Set Y)(α:I→X) where
  h : ℝ
  J : Set ℝ
  K : Set ℝ
  fine : ProperIdealPath h 0 0 J K
  P : ℂ→Y
  cont : ContinuousOn P (S h)
  proj : ∀t∈Ioo (0:I) 1,p (α t)=P (fine.path t)
  ε : ℝ
  pos : 0<ε
  low : ∀z∈S h,z.im<ε→P z∈O

/-- Actual compact gap certificate yields the exact old collar
component equality, using only one genuine fine strip path. -/
theorem PhysicalLowerGap.actual_contact_component {X Y:Type*}
    [TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:IsCoveringMap p){O:Set Y}(hO:IsOpen O)
    {x y:X}(α:Path x y)(hx:p x∈O)(hy:p y∈O)
    (G:PhysicalLowerGap p O α):
    y∈connectedComponentIn (p⁻¹'O) x:=
  actual_proper_lower_gap_same_collar hp hO α hx hy G.fine G.cont G.proj G.pos G.low

/-- Actual first ideal gap certificate, where no old physical
start is required, gives the true attached terminal contact.
-/
theorem PhysicalLowerGap.actual_ideal_component {X Y:Type*}
    [TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:IsCoveringMap p){O:Set Y}(hO:IsOpen O)
    {x:X}{α:I→X}(hα:ContinuousOn α (Ioc (0:I) 1))(hy:p (α 1)∈O)
    (hIni:∃δ>0,∀r∈Ioo (0:I) 1,(r:ℝ)<δ→α r∈connectedComponentIn (p⁻¹'O) x)
    (G:PhysicalLowerGap p O α):
    α 1∈connectedComponentIn (p⁻¹'O) x:=
  actual_ideal_first_proper_gap_same_collar hp hO hα hy hIni G.fine G.cont G.proj G.pos G.low

/-- Actual prefix of a completed lifted curve from its ideal
lower tail to the unique nontrivial middle. If every preceding
gap has the actual flower-trivial fine class, then its terminal
contact is in exactly the original attached old collar component.
Neither gap-wise label equality nor finiteness of contacts is
an assumption. All gaps can have different genuine fine covers. -/
theorem actual_ideal_prefix_from_physical_gaps {X Y:Type*}
    [TopologicalSpace X][LocallyConnectedSpace X][T2Space X]
    [TopologicalSpace Y]{p:X→Y}(hp:IsCoveringMap p)
    {O:Set Y}(hO:IsOpen O){Z:Set X}(hZ:IsClosed Z)(hZO:Z⊆p⁻¹'O)
    {b:ℝ}(hb:0<b){g:ℝ→X}(hg:ContinuousOn g (Ioc 0 b))
    {x:X}(hx:p x∈O)(hFinal:g b∈Z)
    (hStart:∃ε>0,∀t∈Ioo (0:ℝ) ε,g t∈connectedComponentIn (p⁻¹'O) x)
    (hGap:∀s t:ℝ,s∈Ioc 0 b→t∈Ioc 0 b→ g s∈Z→ g t∈Z→s<t→
      (∀r∈Ioo s t,g r∉Z)→Nonempty (PhysicalLowerGap p O
        (fun u:I=>g (s+(t-s)*(u:ℝ)))))
    (hFirst:∀t∈Ioc (0:ℝ) b,g t∈Z→(∀r∈Ioo (0:ℝ) t,g r∉Z)→
      Nonempty (PhysicalLowerGap p O (fun u:I=>g (t*(u:ℝ))))):
    g b∈connectedComponentIn (p⁻¹'O) x:=by
  apply actual_ideal_prefix_same_collar (hO.preimage hp.continuous) hZ hZO hb hg hx hFinal hStart
  · intro s t hs ht hsZ htZ hst hNo
    obtain ⟨G⟩:=hGap s t hs ht hsZ htZ hst hNo
    let q:I→ℝ:=fun u=>s+(t-s)*(u:ℝ)
    have hq:Continuous q:=by dsimp [q];fun_prop
    have hqJ:∀u:I,q u∈Ioc (0:ℝ) b:=by
      intro u
      refine ⟨hs.1.trans_le ?_,?_⟩
      · dsimp [q];exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst.le) u.2.1)
      · calc
          q u≤t:=by dsimp [q];nlinarith [mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.mpr hst.le)]
          _≤b:=ht.2
    let α:Path (g s) (g t):=⟨⟨g∘q,hg.comp_continuous hq hqJ⟩,by simp [q],by simp [q]⟩
    exact G.actual_contact_component hp hO α (hZO hsZ) (hZO htZ)
  · intro t ht htZ hNo
    obtain ⟨G⟩:=hFirst t ht htZ hNo
    let α:I→X:=fun u=>g (t*(u:ℝ))
    have hα:ContinuousOn α (Ioc (0:I) 1):=hg.comp
      (continuous_const.mul continuous_subtype_val).continuousOn
      (fun u hu=>⟨mul_pos ht.1 hu.1,(mul_le_of_le_one_right ht.1.le u.2.2).trans ht.2⟩)
    obtain ⟨ε,hε,hIni⟩:=hStart
    have hNear:∃δ>0,∀r∈Ioo (0:I) 1,(r:ℝ)<δ→α r∈connectedComponentIn (p⁻¹'O) x:=by
      refine ⟨ε/t,div_pos hε ht.1,fun r hr hq=>?_⟩
      apply hIni
      exact ⟨mul_pos ht.1 hr.1,by rw [mul_comm];exact (lt_div_iff₀ ht.1).mp hq⟩
    have hy:p (α 1)∈O:=by simpa [α] using hZO htZ
    have he:=G.actual_ideal_component hp hO hα hy hNear
    simpa [α] using he

end GeneralMultibrot.ActualDLAttachedPrefixLabels
