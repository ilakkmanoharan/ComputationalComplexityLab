from pathlib import Path
from reportlab.lib import colors
from reportlab.lib.styles import getSampleStyleSheet,ParagraphStyle
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, KeepTogether, Preformatted
from xml.sax.saxutils import escape
import re
d=Path(__file__).parent
styles=getSampleStyleSheet()
styles.add(ParagraphStyle(name="ArticleTitle",fontName="Helvetica-Bold",fontSize=18,leading=22,spaceAfter=12,textColor=colors.HexColor("#183153")))
styles.add(ParagraphStyle(name="ArticleHead",fontName="Helvetica-Bold",fontSize=12,leading=15,spaceBefore=12,spaceAfter=6,textColor=colors.HexColor("#183153"),keepWithNext=True))
styles.add(ParagraphStyle(name="ArticleBody",fontName="Helvetica",fontSize=10.5,leading=14,spaceAfter=8,splitLongWords=True,allowWidows=0,allowOrphans=0))
style=styles["ArticleBody"]
items=[]
for block in d.joinpath("manuscript.md").read_text().split("\n\n"):
    block=block.strip()
    if not block:continue
    block=block.replace("“",'"').replace("”",'"').replace("’","'").replace("–","-").replace("—","-").replace("·","|")
    if block.startswith("# "):
        items.append(Paragraph(escape(block[2:]),styles["ArticleTitle"]))
    elif block.startswith("## "):
        items.append(Paragraph(escape(block[3:]),styles["ArticleHead"]))
    elif block.startswith("Sample counts"):
        lines=block.split("\n");items.append(Paragraph(escape(lines[0]),style))
        items.append(Preformatted("\n".join(lines[1:]),styles["Code"]))
        items.append(Spacer(1,10))
    else:
        p=escape(block).replace("\n","<br/>")
        items.append(Paragraph(p,style))
def footer(canvas,doc):
    canvas.setStrokeColor(colors.HexColor("#d7e0ea"));canvas.line(54,48,558,48)
    canvas.setFont("Helvetica",8);canvas.setFillColor(colors.HexColor("#586778"));canvas.drawString(54,34,"Outreach Quest | Technical review candidate");canvas.drawRightString(558,34,str(doc.page))
SimpleDocTemplate(str(d/"manuscript.pdf"),pagesize=letter,leftMargin=54,rightMargin=54,topMargin=50,bottomMargin=60,title="Sharp Cache Cardinalities for Three Exhaustive Selector Contracts",author="Ilakkuvaselvi Manoharan").build(items,onFirstPage=footer,onLaterPages=footer)
