import os, shutil
import re
import json
import random
import smtplib
import time
import calendar
import tkinter as tk
from tkinter import messagebox
import customtkinter as ctk
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
import firebase_admin
from firebase_admin import credentials, db
from PIL import Image, ImageDraw, ImageTk, ImageGrab
from groq import Groq
import pyperclip
import cv2
from datetime import datetime
import google.generativeai as genai
import asyncio
import edge_tts
import pygame
import speech_recognition as sr
import sys
import whisper
import queue
import threading
import requests
import webbrowser
import spotipy
from spotipy.oauth2 import SpotifyClientCredentials
import subprocess
import platform
from pytube import Search
import contextlib
import serial
import atexit
from gnews import GNews
import warnings
import logging
from tkinter import filedialog
import math

warnings.filterwarnings("ignore", message="You are using `torch.load` with `weights_only=False`")
logging.getLogger("groq").setLevel(logging.ERROR)
logging.getLogger("httpx").setLevel(logging.ERROR)

CREDENTIALS_FILE = "../Data/Login Data/credentials.json"
SERVICE_ACCOUNT_FILE = "../Data/ServiceAccountKey.json"
DATABASE_URL = "-"
EYE_ICON_PATH = "../Data/UI/eye.png"
EYE_OFF_ICON_PATH = "../Data/UI/eye_off.png"
BACK_ARROW_ICON_PATH = "../Data/UI/arrow.png"
HISTORY_PATH = "../Data/UI/history.png"
HOME_PATH = "../Data/UI/home.png"
CHAT_PATH = "../Data/UI/chat.png"
default_image_path = "../Data/Profile Pic/profile.jpg"
IMAGE_PATH = "../Data/UI/image.png"
SEND_PATH = "../Data/UI/send.png"

wake_word = ['Astra', 'Astro', 'Aslan']
groq_client = Groq(api_key="-")
genai.configure(api_key="-")
base_model = whisper.load_model("turbo").to("cuda")

PRIMARY_COLOR = "#6a4dfc"
TEXT_COLOR = "#000000"
BG_COLOR = "#ffffff"
PLACEHOLDER_COLOR = "#444444"
GRADIENT_COLOR1 = "#fbf3fe"
GRADIENT_COLOR2 = "#e7f0ff"
PREMIUM_BG = "#faf3fe"
HEADER_BG = "#f2f1fe"

TITLE_FONT = ("Lato", 24, "bold")
SUBTITLE_FONT = ("Lato", 14)
BUTTON_FONT = ("Lato", 12, "bold")
TEXT_FONT = ("Lato", 10, "bold")

gui_queue = queue.Queue()

atexit.register(lambda: arduino and arduino.close())

try:
    arduino = serial.Serial('COM4', 9600, timeout=1)
    time.sleep(2)  # Give Arduino time to initialize
except serial.SerialException as e:
    print(f"Failed to connect to Arduino: {e}")
    arduino = None

audio_playing = False
audio_interrupt = False
audio_lock = threading.Lock()

current_news_links = []

history_file = None

chat_log = []


def log_chat(user_prompt, Astra_response):
    now = datetime.now()
    timestamp = now.strftime("%I:%M %p")
    chat_log.append(f"[{timestamp}] You: {user_prompt}\n")
    chat_log.append(f"[{timestamp}] Astra: {Astra_response}\n\n")


def save_chat_history(email):
    global chat_log, history_file

    if not chat_log:
        return

    now = datetime.now()
    file_timestamp = now.strftime(f"{email},%Y-%m-%d %I-%M %p")
    history_dir = "../Data/History"
    os.makedirs(history_dir, exist_ok=True)

    try:
        # Use the entire conversation for better topic summarization
        convo_preview = "".join(chat_log[-10:])  # last few messages

        topic_prompt = f"Summarize the following conversation topic in 1 to 3 words max.\n{convo_preview}"
        topic_summary = groq_client.chat.completions.create(
            model="llama-3.3-70b-versatile",
            messages=[
                {"role": "system", "content": "You are a concise summarizer. "
                                              "Only return a very short, meaningful topic summary in 1-3 words. No quotes, no extra explanations."},
                {"role": "user", "content": topic_prompt}
            ]
        ).choices[0].message.content.strip().title().replace(" ", "_")
        topic_summary = re.sub(r'[\\/*?:"<>|]', "", topic_summary)
    except Exception as e:
        topic_summary = "General_Conversation"

    history_file = os.path.join(history_dir, f"{file_timestamp}, {topic_summary}.txt")

    with open(history_file, "w", encoding="utf-8") as f:
        f.write(f"Chat started at {now.strftime('%I:%M:%S %p, %d %B %Y')}\n\n")
        f.writelines(chat_log)

    chat_log.clear()  # Reset after saving


def initialize_firebase():
    cred = credentials.Certificate(SERVICE_ACCOUNT_FILE)
    firebase_admin.initialize_app(cred, {'databaseURL': DATABASE_URL})
    return db.reference('Accounts')


class AstraApp:
    def __init__(self):
        self.root = tk.Tk()  # Make sure root is initialized first
        self.accounts_ref = initialize_firebase()
        self.current_window = None
        self.current_user = None
        self.stop_listening = None
        self.audio_playing = False
        self.audio_interrupt = False
        self.time_label_update_job = None
        self.current_email = ''
        self.otp_data = {}
        self.setup_window()
        self.preloaded_gif_frames = self.load_gif_frames("../Data/UI/Animation 2.gif")
        self.show_welcome_screen()
        self.root.mainloop()

    def setup_window(self):
        self.root.title("Astra")
        self.root.geometry("1366x800")
        self.root.configure(bg=TEXT_COLOR)
        self.root.resizable(False, False)

        screen_width = self.root.winfo_screenwidth()
        screen_height = self.root.winfo_screenheight()
        x = (screen_width // 2) - (1366 // 2)
        y = (screen_height // 2) - (800 // 2)
        self.root.geometry(f"1366x800+{x}+{y}")

        self.root.protocol("WM_DELETE_WINDOW", self.on_close)

    def clear_window(self):
        if self.current_window:
            self.current_window.destroy()
        self.current_window = tk.Frame(self.root, bg="black")
        self.current_window.place(relwidth=1, relheight=1)

    def on_close(self):
        self.root.destroy()
        save_chat_history(self.current_email)
        files_to_remove = [
            "../Data/command.wav",
            "../Data/output.mp3",
            "../Data/screenshot.jpg",
            "../Data/webcam.jpg"
        ]

        for file_path in files_to_remove:
            try:
                if os.path.exists(file_path):
                    os.remove(file_path)
            except Exception as e:
                print(f"Error deleting {file_path}: {e}")

        os._exit(0)

    def load_gif_frames(self, gif_path):
        if not os.path.exists(gif_path):
            return []

        frames = []
        try:
            gif = Image.open(gif_path)
            width, height = 1600, 800  # or dynamically use self.root.winfo_width()
            for frame_index in range(gif.n_frames):
                gif.seek(frame_index)
                frame_image = gif.copy().resize((width, height), Image.LANCZOS)
                frames.append(ImageTk.PhotoImage(frame_image))
            return frames
        except Exception as e:
            print(f"[ERROR] Failed to load GIF frames: {e}")
            return []

    @staticmethod
    def draw_background():
        img = Image.new("RGBA", (1366, 800), (255, 255, 255, 255))
        circle_color = (220, 210, 240, 120)
        circles = [
            ((220, 100), 180), ((1100, 120), 100),
            ((150, 400), 40), ((1220, 450), 50),
            ((250, 700), 160), ((1250, 700), 45)
        ]

        for center, radius in circles:
            layer = Image.new("RGBA", img.size, (0, 0, 0, 0))
            draw = ImageDraw.Draw(layer)
            x, y = center
            bbox = [x - radius, y - radius, x + radius, y + radius]
            draw.ellipse(bbox, fill=circle_color)
            img.alpha_composite(layer)

        return ImageTk.PhotoImage(img.convert("RGBA"))

    @staticmethod
    def draw_background2():
        width, height = 1366, 800

        # Convert hex colors to RGB
        def hex_to_rgb(hex_color):
            hex_color = hex_color.lstrip('#')
            return tuple(int(hex_color[i:i + 2], 16) for i in (0, 2, 4))

        # Interpolate between two colors
        def interpolate_color(color1, color2, factor):
            return tuple(int(color1[i] + (color2[i] - color1[i]) * factor) for i in range(3))

        # Create RGB to hex function
        def rgb_hex(r, g, b):
            return f"#{r:02x}{g:02x}{b:02x}"

        color1_rgb = hex_to_rgb(GRADIENT_COLOR1)
        color2_rgb = hex_to_rgb(GRADIENT_COLOR2)

        # Create gradient image
        img = Image.new("RGB", (width, height))
        draw = ImageDraw.Draw(img)

        for y in range(height):
            factor = y / height
            r, g, b = interpolate_color(color1_rgb, color2_rgb, factor)
            draw.line([(0, y), (width, y)], fill=(r, g, b))

        return ImageTk.PhotoImage(img)

    def create_auth_button(self, y, button_type="sign_in", width=200, height=50):
        frame = tk.Frame(self.current_window, bg=BG_COLOR)
        canvas = tk.Canvas(frame, width=width, height=height, bg=BG_COLOR, highlightthickness=0)
        canvas.pack()

        r, border_width = 25, 2

        if button_type == "sign_in":
            # Draw rounded corners (filled)
            canvas.create_arc(0, 0, r * 2, r * 2, start=90, extent=90, fill=BG_COLOR, outline=BG_COLOR)
            canvas.create_arc(width - r * 2, 0, width, r * 2, start=0, extent=90, fill=BG_COLOR, outline=BG_COLOR)
            canvas.create_arc(width - r * 2, height - r * 2, width, height, start=270, extent=90, fill=BG_COLOR,
                              outline=BG_COLOR)
            canvas.create_arc(0, height - r * 2, r * 2, height, start=180, extent=90, fill=BG_COLOR, outline=BG_COLOR)
            canvas.create_rectangle(r, 0, width - r, height, fill=BG_COLOR, outline=BG_COLOR)
            canvas.create_rectangle(0, r, width, height - r, fill=BG_COLOR, outline=BG_COLOR)

            # Draw black border
            for start, extent, coords in [
                (90, 90, (1, 1, r * 2 - 1, r * 2 - 1)),
                (0, 90, (width - r * 2 + 1, 1, width - 1, r * 2 - 1)),
                (270, 90, (width - r * 2 + 1, height - r * 2 + 1, width - 1, height - 1)),
                (180, 90, (1, height - r * 2 + 1, r * 2 - 1, height - 1))
            ]:
                canvas.create_arc(*coords, start=start, extent=extent, style='arc', outline=TEXT_COLOR,
                                  width=border_width)

            canvas.create_line(r, 1, width - r, 1, fill=TEXT_COLOR, width=border_width)
            canvas.create_line(r, height - 1, width - r, height - 1, fill=TEXT_COLOR, width=border_width)
            canvas.create_line(1, r, 1, height - r, fill=TEXT_COLOR, width=border_width)
            canvas.create_line(width - 1, r, width - 1, height - r, fill=TEXT_COLOR, width=border_width)

            # Add text
            canvas.create_text(width // 2, height // 2, text="SIGN IN", font=BUTTON_FONT, fill=TEXT_COLOR)

            # Event binding
            canvas.bind("<Button-1>", lambda e: self.show_login_screen())

        elif button_type == "sign_up":
            # Draw purple rounded background
            for coords in [
                (0, 0, r * 2, r * 2),
                (width - r * 2, 0, width, r * 2),
                (0, height - r * 2, r * 2, height),
                (width - r * 2, height - r * 2, width, height)
            ]:
                canvas.create_oval(*coords, fill=PRIMARY_COLOR, outline=PRIMARY_COLOR)

            canvas.create_rectangle(r, 0, width - r, height, fill=PRIMARY_COLOR, outline=PRIMARY_COLOR)
            canvas.create_rectangle(0, r, width, height - r, fill=PRIMARY_COLOR, outline=PRIMARY_COLOR)

            # Add text
            canvas.create_text(width // 2, height // 2, text="SIGN UP", font=BUTTON_FONT, fill=BG_COLOR)

            # Event binding
            canvas.bind("<Button-1>", lambda e: self.show_signup_screen())

        # Set hand cursor on hover
        canvas.bind("<Enter>", lambda e: canvas.config(cursor="hand2"))
        canvas.bind("<Leave>", lambda e: canvas.config(cursor=""))

        frame.place(y=y)
        return frame

    def toggle_password(self, password_entry, eye_button, show_pw, eye_img, eye_off_img):
        show_pw[0] = not show_pw[0]
        password_entry.configure(show="" if show_pw[0] else "●")
        eye_button.configure(image=eye_off_img if show_pw[0] else eye_img)

    def toggle_confirm_password(self, confirm_entry, confirm_eye_button, show_confirm_pw, eye_img, eye_off_img):
        show_confirm_pw[0] = not show_confirm_pw[0]
        confirm_entry.configure(show="" if show_confirm_pw[0] else "●")
        confirm_eye_button.configure(image=eye_off_img if show_confirm_pw[0] else eye_img)

    def load_credentials(self):
        if os.path.exists(CREDENTIALS_FILE):
            with open(CREDENTIALS_FILE, "r") as file:
                return json.load(file)
        return None

    def save_credentials(self, email, password):
        with open(CREDENTIALS_FILE, "w") as file:
            json.dump({"email": email, "password": password}, file)

    def remove_credentials(self):
        if os.path.exists(CREDENTIALS_FILE):
            os.remove(CREDENTIALS_FILE)

    def add_entry(self, form_frame, label_text, placeholder, show=None):
        label = tk.Label(form_frame, text=label_text, font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR,
                         anchor="w")
        entry = ctk.CTkEntry(form_frame, placeholder_text=placeholder, width=350, height=45,
                             font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR,
                             text_color=TEXT_COLOR, placeholder_text_color=PLACEHOLDER_COLOR, show=show)
        return (label, {'anchor': 'w', 'fill': 'x'}), (entry, {'pady': (5, 20)}), entry

    def validate_birthdate(self, year_text, month_text, day_text):
        if not year_text or month_text == "Month" or day_text == "Day":
            return None, "Please fill in all birthdate fields (Year, Month, Day)."

        if not year_text.isdigit() or len(year_text) != 4:
            return None, "Year must be exactly 4 digits."

        year = int(year_text)
        if year < 1900 or year > 2012:
            return None, "Year must be between 1900 and 2012."

        month_names = {
            "January": 1, "February": 2, "March": 3, "April": 4,
            "May": 5, "June": 6, "July": 7, "August": 8,
            "September": 9, "October": 10, "November": 11, "December": 12
        }
        month = month_names.get(month_text)
        day = int(day_text)

        max_days = calendar.monthrange(year, month)[1]
        if day > max_days:
            return None, f"Invalid day for {month_text} {year}. Maximum is {max_days}."

        return f"{year:04d}-{month:02d}-{day:02d}", None

    @staticmethod
    def sanitize_email(email):
        """Sanitize email to be used as Firebase key."""
        return re.sub(r'[@.]', '_', email)

    def validate_email(self, email):
        if not re.match(r'^[a-zA-Z0-9_.+-]+@[a-zA-Z0-9-]+\.[a-zA-Z0-9-.]+$', email):
            return 'error1'
        elif self.accounts_ref.child(self.sanitize_email(email)).get():
            return 'error2'

    def validate_name(self, name):
        if not re.match(r'^[ a-zA-Z0-9_-]+$', name):
            return 'error'

    def validate_password(self, password, confirm_password):
        if not re.match(r'^(?=.*[A-Z])(?=.*[a-z])(?=.*\d)(?=.*[!@#$%^&*(),.?":{}|<>]).{8,}$', password):
            return 'error1'
        elif password != confirm_password:
            return 'error2'

    def send_otp_email(self, recipient_email, otp_code):
        sender_email = 'jinxaiassistant@gmail.com'
        app_password = 'odjx cbhh dpoj pkrh'

        msg = MIMEMultipart("alternative")
        msg['Subject'] = 'Your Astra AI Assistant Verification Code'
        msg['From'] = f'Astra AI Assistant <{sender_email}>'
        msg['To'] = recipient_email
        msg['Reply-To'] = 'noreply@astra-ai.com'  # Use a proper no-reply address

        # Enhanced plain text version
        plain_text = f"""
    Dear User,

    Thank you for choosing Astra AI Assistant.

    Your verification code is: {otp_code}

    This code will expire in 10 minutes for security purposes. Please enter it in the application to complete your verification.

    If you did not request this verification code, please disregard this email. Your account remains secure.

    For support, please contact us at support@astra-ai.com

    Best regards,
    The Astra AI Assistant Team

    ---
    This is an automated message. Please do not reply to this email.
    """

        # Professional HTML version with better styling
        html_content = f"""
    <!DOCTYPE html>
    <html lang="en">
    <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <title>Verification Code</title>
    </head>
    <body style="margin: 0; padding: 0; font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif; background-color: #f8f9fa;">
        <div style="max-width: 600px; margin: 20px auto; background-color: #ffffff; border-radius: 8px; box-shadow: 0 2px 10px rgba(0,0,0,0.1); overflow: hidden;">

            <!-- Header -->
            <div style="background: linear-gradient(135deg, #667eea 0%, #764ba2 100%); padding: 30px 40px; text-align: center;">
                <h1 style="color: #ffffff; margin: 0; font-size: 24px; font-weight: 300;">Astra AI Assistant</h1>
            </div>

            <!-- Main Content -->
            <div style="padding: 40px; text-align: center;">
                <h2 style="color: #333333; font-size: 24px; margin-bottom: 20px; font-weight: 400;">Verification Required</h2>

                <p style="color: #666666; font-size: 16px; line-height: 1.6; margin-bottom: 30px;">
                    Thank you for choosing Astra AI Assistant. Please use the verification code below to complete your account setup.
                </p>

                <!-- OTP Code Box -->
                <div style="background-color: #f8f9fa; border: 2px dashed #667eea; border-radius: 8px; padding: 20px; margin: 30px 0; display: inline-block;">
                    <p style="color: #333333; font-size: 14px; margin: 0 0 10px 0; text-transform: uppercase; letter-spacing: 1px; font-weight: 600;">Your Verification Code</p>
                    <p style="color: #667eea; font-size: 32px; font-weight: bold; margin: 0; letter-spacing: 4px; font-family: 'Courier New', monospace;">{otp_code}</p>
                </div>

                <div style="background-color: #fff3cd; border-left: 4px solid #ffc107; padding: 15px; margin: 20px 0; text-align: left;">
                    <p style="color: #856404; margin: 0; font-size: 14px;">
                        <strong>⚠️ Important:</strong> This code expires in <strong>10 minutes</strong> for your security.
                    </p>
                </div>

                <p style="color: #666666; font-size: 14px; line-height: 1.6; margin-top: 30px;">
                    If you didn't request this verification code, please ignore this email. Your account remains secure and no action is required.
                </p>
            </div>

            <!-- Footer -->
            <div style="background-color: #f8f9fa; padding: 30px 40px; border-top: 1px solid #e9ecef;">
                <p style="color: #6c757d; font-size: 12px; margin: 0 0 10px 0; text-align: center;">
                    Need help? Contact us at <a href="mailto:support@astra-ai.com" style="color: #667eea; text-decoration: none;">support@astra-ai.com</a>
                </p>
                <p style="color: #6c757d; font-size: 12px; margin: 0; text-align: center;">
                    This is an automated message from Astra AI Assistant. Please do not reply to this email.
                </p>
                <div style="text-align: center; margin-top: 20px;">
                    <p style="color: #adb5bd; font-size: 11px; margin: 0;">
                        © 2024 Astra AI Assistant. All rights reserved.
                    </p>
                </div>
            </div>
        </div>
    </body>
    </html>
    """

        # Attach both versions
        msg.attach(MIMEText(plain_text.strip(), "plain"))
        msg.attach(MIMEText(html_content.strip(), "html"))

        try:
            with smtplib.SMTP('smtp.gmail.com', 587) as server:
                server.starttls()
                server.login(sender_email, app_password)
                server.send_message(msg)
                return True
        except smtplib.SMTPAuthenticationError:
            messagebox.showerror("Authentication Error",
                                 "Failed to authenticate with email server. Please check your credentials.")
            return False
        except smtplib.SMTPRecipientsRefused:
            messagebox.showerror("Invalid Email", "The recipient email address was rejected.")
            return False
        except smtplib.SMTPServerDisconnected:
            messagebox.showerror("Connection Error", "Lost connection to email server. Please try again.")
            return False
        except Exception as e:
            messagebox.showerror("Email Error", f"Failed to send verification code: {str(e)}")
            return False

    def get_gradient_color_at(self, y_position):
        def hex_to_rgb(hex_color):
            hex_color = hex_color.lstrip('#')
            return tuple(int(hex_color[i:i + 2], 16) for i in (0, 2, 4))

        def rgb_to_hex(rgb):
            return f"#{rgb[0]:02x}{rgb[1]:02x}{rgb[2]:02x}"

        color1 = hex_to_rgb(GRADIENT_COLOR1)
        color2 = hex_to_rgb(GRADIENT_COLOR2)
        factor = y_position / 800  # since height is 800

        blended = tuple(int(color1[i] + (color2[i] - color1[i]) * factor) for i in range(3))
        return rgb_to_hex(blended)

    def create_card(self, parent, x, y, width, height, title, subtitle):
        canvas = tk.Canvas(parent, width=width, height=height, bg=self.get_gradient_color_at(y + height // 2),
                           highlightthickness=0)
        canvas.place(x=x, y=y)

        radius = 25
        fill_color = "#ffffff"

        # Rounded rectangle drawing
        def rounded_rect(x1, y1, x2, y2, r, **kwargs):
            points = [
                (x1 + r, y1),
                (x2 - r, y1),
                (x2, y1),
                (x2, y1 + r),
                (x2, y2 - r),
                (x2, y2),
                (x2 - r, y2),
                (x1 + r, y2),
                (x1, y2),
                (x1, y2 - r),
                (x1, y1 + r),
                (x1, y1),
            ]
            # Create 4 arcs for the corners
            canvas.create_arc(x2 - 2 * r, y1, x2, y1 + 2 * r, start=0, extent=90, fill=fill_color, outline=fill_color)
            canvas.create_arc(x1, y1, x1 + 2 * r, y1 + 2 * r, start=90, extent=90, fill=fill_color, outline=fill_color)
            canvas.create_arc(x1, y2 - 2 * r, x1 + 2 * r, y2, start=180, extent=90, fill=fill_color, outline=fill_color)
            canvas.create_arc(x2 - 2 * r, y2 - 2 * r, x2, y2, start=270, extent=90, fill=fill_color, outline=fill_color)

            # Draw rectangles to fill sides and center
            canvas.create_rectangle(x1 + r, y1, x2 - r, y2, fill=fill_color, outline=fill_color)
            canvas.create_rectangle(x1, y1 + r, x2, y2 - r, fill=fill_color, outline=fill_color)

        rounded_rect(0, 0, width, height, radius)

        # Add the text
        canvas.create_text(20, 20, anchor="nw", text=title, font=("Lato", 14, "bold"), fill=TEXT_COLOR)
        canvas.create_text(20, 50, anchor="nw", text=subtitle, font=("Lato", 10), fill=PLACEHOLDER_COLOR,
                           width=width - 40)

        return canvas

    def create_gradient_border_button(self, x, y, width=150, height=40, radius=20):
        border_thickness = 2.6
        gradient_colors = ["#d946ef", "#06b6d4"]  # Pink to Cyan

        # Get background color for seamless blending
        background_color = self.get_gradient_color_at(y + height // 2)

        # Helper function to convert hex to RGB
        def hex_to_rgb(hex_color):
            hex_color = hex_color.lstrip('#')
            return tuple(int(hex_color[i:i + 2], 16) for i in (0, 2, 4))

        # Create horizontal gradient
        def create_horizontal_gradient(w, h, colors):
            gradient = Image.new("RGB", (w, h))
            start_rgb = hex_to_rgb(colors[0])
            end_rgb = hex_to_rgb(colors[1])

            for x in range(w):
                ratio = x / (w - 1) if w > 1 else 0
                r = int(start_rgb[0] + (end_rgb[0] - start_rgb[0]) * ratio)
                g = int(start_rgb[1] + (end_rgb[1] - start_rgb[1]) * ratio)
                b = int(start_rgb[2] + (end_rgb[2] - start_rgb[2]) * ratio)

                for y in range(h):
                    gradient.putpixel((x, y), (r, g, b))

            return gradient

        # Create the gradient border image
        img = Image.new("RGBA", (width, height), (0, 0, 0, 0))
        border_mask = Image.new("L", (width, height), 0)
        draw_mask = ImageDraw.Draw(border_mask)

        # Outer rounded rectangle
        draw_mask.rounded_rectangle(
            (0, 0, width - 1, height - 1),
            radius=radius,
            fill=255
        )

        # Inner rounded rectangle (hollow center)
        inner_radius = max(0, radius - border_thickness)
        draw_mask.rounded_rectangle(
            (border_thickness, border_thickness,
             width - border_thickness - 1, height - border_thickness - 1),
            radius=inner_radius,
            fill=0
        )

        # Create and apply gradient
        gradient_img = create_horizontal_gradient(width, height, gradient_colors)
        img.paste(gradient_img, (0, 0), mask=border_mask)
        border_img = ImageTk.PhotoImage(img)

        # Create main container frame
        button_frame = tk.Frame(self.current_window, bg=background_color)
        button_frame.place(x=x, y=y, width=width, height=height)

        # Border image label
        border_label = tk.Label(
            button_frame,
            image=border_img,
            bg=background_color,
            bd=0,
            cursor="hand2"
        )
        border_label.image = border_img  # Keep reference
        border_label.pack(fill="both", expand=True)

        # Text overlay
        text_label = tk.Label(
            button_frame,
            text="Try Premium ✨",
            font=BUTTON_FONT,
            fg=TEXT_COLOR,
            bg=background_color,
            cursor="hand2"
        )
        text_label.place(relx=0.5, rely=0.5, anchor="center")

        # Event handlers
        def on_enter(event):
            button_frame.configure(cursor="hand2")

        def on_leave(event):
            button_frame.configure(cursor="")

        def on_click(event=None):
            self.show_go_premium_screen()

        # Bind events to all components
        for widget in [button_frame, border_label, text_label]:
            widget.bind("<Enter>", on_enter)
            widget.bind("<Leave>", on_leave)
            widget.bind("<Button-1>", on_click)

        return button_frame

    def draw_rounded_rectangle(self, canvas, x1, y1, x2, y2, radius, fill):
        canvas.create_arc(x2 - 2 * radius, y1, x2, y1 + 2 * radius, start=0, extent=90, fill=fill, outline=fill)
        canvas.create_arc(x1, y1, x1 + 2 * radius, y1 + 2 * radius, start=90, extent=90, fill=fill, outline=fill)
        canvas.create_arc(x1, y2 - 2 * radius, x1 + 2 * radius, y2, start=180, extent=90, fill=fill, outline=fill)
        canvas.create_arc(x2 - 2 * radius, y2 - 2 * radius, x2, y2, start=270, extent=90, fill=fill, outline=fill)
        canvas.create_rectangle(x1 + radius, y1, x2 - radius, y2, fill=fill, outline=fill)
        canvas.create_rectangle(x1, y1 + radius, x2, y2 - radius, fill=fill, outline=fill)

    def create_feature_card(self, x, y, icon_path, title, subtitle, button_text, command):
        card_width, card_height = 220, 260
        canvas = tk.Canvas(self.current_window, width=card_width, height=card_height,
                           bg=self.get_gradient_color_at(y + card_height // 2), highlightthickness=0)
        canvas.place(x=x, y=y)

        self.draw_rounded_rectangle(canvas, 0, 0, card_width, card_height, 25, "#ffffff")

        if os.path.exists(icon_path):
            img = Image.open(icon_path).resize((60, 60), Image.Resampling.LANCZOS)
            photo = ImageTk.PhotoImage(img)
            icon_label = tk.Label(self.current_window, image=photo, bg="#ffffff")
            icon_label.image = photo
            icon_label.place(x=x + (card_width - 60) // 2, y=y + 30)

        tk.Label(self.current_window, text=title, font=("Lato", 14, "bold"),
                 bg="#ffffff", fg=TEXT_COLOR).place(x=x, y=y + 115, width=card_width)

        tk.Label(self.current_window, text=subtitle, font=("Lato", 11),
                 bg="#ffffff", fg=PLACEHOLDER_COLOR).place(x=x, y=y + 145, width=card_width)

        btn_canvas = tk.Canvas(self.current_window, width=100, height=40, bg="#ffffff", highlightthickness=0)
        btn_canvas.place(x=x + (card_width - 100) // 2, y=y + card_height - 56)
        self.draw_rounded_rectangle(btn_canvas, 0, 0, 100, 40, 20, "#000000")
        btn_canvas.create_text(50, 20, text=button_text, font=("Lato", 10, "bold"), fill="#ffffff", anchor="c")

        btn_canvas.bind("<Button-1>", lambda e: command())
        btn_canvas.bind("<Enter>", lambda e: btn_canvas.config(cursor="hand2"))

    def create_history_item(self, x, y, title, timestamp, filepath, from_home=True):
        email = self.current_email

        item_width, item_height = 740, 60
        canvas = tk.Canvas(
            self.current_window,
            width=item_width,
            height=item_height,
            bg=self.get_gradient_color_at(y + item_height // 2),
            highlightthickness=0
        )
        canvas.place(x=x, y=y)

        # Draw card background
        self.draw_rounded_rectangle(canvas, 0, 0, item_width, item_height, 15, "#ffffff")

        # Optional icon
        if os.path.exists(HISTORY_PATH):
            icon_img = Image.open(HISTORY_PATH).resize((20, 20), Image.Resampling.LANCZOS)
            icon_photo = ImageTk.PhotoImage(icon_img)
            canvas.image = icon_photo  # prevent GC
            canvas.create_image(15, item_height // 2, image=icon_photo, anchor="w")

        # Title & timestamp
        canvas.create_text(45, item_height // 2 - 12, anchor="nw", text=title,
                           font=("Lato", 10, "bold"), fill=TEXT_COLOR)
        canvas.create_text(45, item_height // 2 + 4, anchor="nw", text=timestamp,
                           font=("Lato", 8), fill=PLACEHOLDER_COLOR)

        # Arrow symbol on the right
        canvas.create_text(item_width - 25, item_height // 2 - 6, anchor="nw",
                           text=">", font=("Lato", 12, "bold"), fill=PLACEHOLDER_COLOR)

        # Match the file by name, date, and email
        matched_file = None
        history_folder = "../Data/History"
        title_match = title.replace(" ", "_")
        date_match = timestamp.split(',')[0]

        for file in os.listdir(history_folder):
            if file.endswith(".txt"):
                parts = file.split(',')
                if len(parts) >= 3:
                    file_email = parts[0].strip()
                    file_date = parts[1].strip()
                    file_title = parts[2].strip().replace(".txt", "")
                    if file_email == email and date_match in file_date and title_match in file_title:
                        matched_file = os.path.join(history_folder, file)
                        break

        # Bind click to open chat
        if matched_file:
            canvas.bind("<Button-1>",
                        lambda e, path=matched_file: self.show_history_chat_screen(path, from_home=from_home))

            # Change cursor on hover only if matched
            canvas.bind("<Enter>", lambda e: canvas.config(cursor="hand2"))

    def setup_ui(self):
        top_bar = tk.Frame(self.current_window, bg="white", highlightthickness=0, bd=0)
        top_bar.pack(fill="x", pady=(0, 0))

        self.status_label = tk.Label(
            top_bar,
            text="Say 'Astra' followed by your command",
            font=("Helvetica", 14),
            fg="black",
            bg="white",
            highlightthickness=0,
            bd=0
        )
        self.status_label.pack(pady=(10, 5))

        self.video_frame = tk.Frame(self.current_window, bg="white", highlightthickness=0)
        self.video_frame.pack(expand=True, fill=tk.BOTH)

    def setup_video(self):
        self.frames = self.preloaded_gif_frames
        if not self.frames:
            tk.Label(
                self.video_frame,
                text="GIF not found",
                font=("Helvetica", 16),
                fg="#FF0000",
                bg="white"
            ).pack(expand=True)
            return

        self.gif_index = 0
        self.video_label = tk.Label(self.video_frame, bg="white")
        self.video_label.pack(expand=True, fill=tk.BOTH)
        self.animate_gif()

    def animate_gif(self):
        if hasattr(self, 'frames') and self.frames:
            self.video_label.configure(image=self.frames[self.gif_index])
            self.gif_index = (self.gif_index + 1) % len(self.frames)
            self.video_label.after(5, self.animate_gif)  # Delay in ms (adjust for speed)

    def update_status(self, text):
        self.status_label.config(text=text)

    def check_queue(self):
        try:
            while True:
                task = gui_queue.get_nowait()
                if task[0] == "update_status":
                    self.update_status(task[1])
        except queue.Empty:
            pass
        self.root.after(100, self.check_queue)

    def stop_talk_screen_resources(self):
        # Stop speech recognition
        if self.stop_listening:
            self.stop_listening(wait_for_stop=False)
            self.stop_listening = None

        if hasattr(self, 'time_label_update_job') and self.time_label_update_job:
            self.root.after_cancel(self.time_label_update_job)

        # Interrupt audio if playing
        if self.audio_playing:
            self.audio_interrupt = True
            time.sleep(0.5)

        # Stop pygame audio if initialized
        if pygame.mixer.get_init():
            pygame.mixer.music.stop()
            pygame.mixer.quit()

    def function_call(self, prompt):
        sys_msg = (
            'You are an AI function calling model. You will determine whether extracting the users clipboard content that the user copied, '
            'taking a screenshot, capturing the webcam, telling the time, telling the date, tell the weather if '
            'the user asked anything related to the weather today, telling the news (trending OR viral OR popular OR just the news)of the week or day,'
            'play a song, play a video on youtube, search for something on the web, turn on the bathroom light, turn off the bathroom light,'
            ' turn on the bedroom light, turn off the bedroom light,'
            'or answering a general question is the best for a voice assistant to respond to the users prompt. The webcam can be assumed to be a normal laptop '
            'webcam facing the user, if the user asked about how to add image not from a webcam or on the screen it is a general question.'
            ' You will respond with only one selection from this list: ["extract clipboard", "take screenshot", '
            '"capture webcam", "tell time", "tell date", "tell weather", "tell news", "play song {name of the song}", "play video {name of the video}",'
            ' "search on {name of the search}", "turn on bath", "turn off bath", "turn on bed", "turn off bed", "answer question"] \nDo not respond with anything but the most logical selection '
            'from that list with no explanations. Format the function call name exactly as I listed and for the song, video and search return '
            'the name of the song or the video or the thing he want to search about inside {}. If you are not at least 95% sure just choose answer question.'
        )

        function_convo = [{'role': 'system', 'content': sys_msg},
                          {'role': 'user', 'content': prompt}]

        chat_completion = groq_client.chat.completions.create(messages=function_convo, model='llama3-70b-8192')
        response = chat_completion.choices[0].message
        return response.content

    def get_clipboard_text(self):
        clipboard_content = pyperclip.paste()
        if isinstance(clipboard_content, str):
            return clipboard_content
        else:
            return None

    def take_screenshot(self):
        path = '../Data/screenshot.jpg'
        screenshot = ImageGrab.grab()
        rgb_screenshot = screenshot.convert('RGB')
        rgb_screenshot.save(path, quality=15)

    def tell_time(self):
        now = datetime.now()
        return now.strftime("%I:%M %p")

    def tell_date(self):
        today = datetime.now()
        day = today.day
        month = today.strftime("%B")
        year = today.year

        if 10 <= day <= 20:
            suffix = "th"
        else:
            suffix = {1: "st", 2: "nd", 3: "rd"}.get(day % 10, "th")

        return f"{day}{suffix} of {month}, {year}"

    def tell_weather(self):
        try:
            api_key = "-"
            # Detect city using IP
            loc_res = requests.get("https://ipinfo.io/json")
            city = loc_res.json().get("city", "Cairo") if loc_res.status_code == 200 else "Cairo"

            # Get weather from WeatherAPI
            url = f"http://api.weatherapi.com/v1/forecast.json?key={api_key}&q={city}&days=1"
            res = requests.get(url)

            if res.status_code == 200:
                data = res.json()
                temp = data["current"]["temp_c"]
                high = data["forecast"]["forecastday"][0]["day"]["maxtemp_c"]
                low = data["forecast"]["forecastday"][0]["day"]["mintemp_c"]

                # Friendly, concise response
                response = (
                    f"The current temperature in {city} is {temp}°C. "
                    f"Today's high will reach {high}°C, and the low will be {low}°C."
                )
                return response
            else:
                return f"Sorry, I couldn't fetch the weather info right now."
        except Exception as e:
            return "There was an error while checking the weather."

    def tell_news(self):
        global current_news_links

        google_news = GNews()
        google_news.language = 'english'
        google_news.country = 'United States'
        google_news.max_results = 5

        # Use a reliable topic
        news_results = google_news.get_news_by_topic("WORLD")

        if not news_results:
            return "I couldn't find any global news headlines right now.", []

        speech = "Here are the most important news headlines in the world right now:\n"
        links = []

        for i, article in enumerate(news_results):
            title = article.get('title', 'No title').strip().rstrip('.')
            url = article.get('url', '')
            speech += f"Headline {i + 1}: {title}\n"
            links.append(url)

        current_news_links = links
        return speech.strip(), links

    def play_song(self, song):
        client_id = '-'
        client_secret = '-'

        client_credentials_manager = SpotifyClientCredentials(client_id=client_id, client_secret=client_secret)
        sp = spotipy.Spotify(client_credentials_manager=client_credentials_manager)

        # Search for top 5 tracks
        results = sp.search(q=song, type='track', limit=5)
        tracks = results['tracks']['items']

        if not tracks:
            return "I didn't find the song."

        song_lower = song.lower()
        for track in tracks:
            if track['name'].lower() == song_lower:
                selected_track = track
                break
        else:
            selected_track = max(tracks, key=lambda x: x['popularity'])

        track_uri = selected_track['uri']

        def open_spotify_uri(uri):
            if platform.system() == "Windows":
                os.system(f'start {uri}')
            elif platform.system() == "Darwin":
                subprocess.run(['open', uri])
            elif platform.system() == "Linux":
                subprocess.run(['xdg-open', uri])
            else:
                return "I couldn't open the song."

        open_spotify_uri(track_uri)
        return f"Playing: {selected_track['name']} by {selected_track['artists'][0]['name']}"

    def play_video(self, video):
        @contextlib.contextmanager
        def suppress_stdout():
            with open('/dev/null' if sys.platform != 'win32' else 'nul', 'w') as fnull:
                with contextlib.redirect_stdout(fnull), contextlib.redirect_stderr(fnull):
                    yield

        with suppress_stdout():
            search = Search(video)

        if search.results:
            first_video = search.results[0]
            video_url = first_video.watch_url
            webbrowser.open(video_url)
            return f"Playing: {first_video.title}"
        else:
            return f"I didn't find any videos about '{video}'"

    def search(self, ser):
        API_KEY = "-"  # Replace with your API key
        SEARCH_ENGINE_ID = "-"  # Replace with your search engine ID
        url = f"https://www.googleapis.com/customsearch/v1?q={ser}&key={API_KEY}&cx={SEARCH_ENGINE_ID}"

        try:
            response = requests.get(url)
            response.raise_for_status()
            first_link = response.json()['items'][0]['link']
            webbrowser.open(first_link)
            return f"Opening {ser}."
        except Exception as e:
            return f"I couldn't find anything about {ser}."

    def send_command(self, cmd):
        if not arduino or not arduino.is_open:
            return 'Arduino connection failed or not initialized.'

        command_map = {
            'turn on John': {
                'expected': 'LED1 ON',
                'success': 'The bathroom light is on!',
                'fail': 'There was an error in the connection, make sure that the connection with the bathroom light is working.'
            },
            'turn off John': {
                'expected': 'LED1 OFF',
                'success': 'The bathroom light is off!',
                'fail': 'There was an error in the connection, make sure that the connection with the bathroom light is working.'
            },
            'turn on': {
                'expected': 'LED2 ON',
                'success': 'The bedroom light is on!',
                'fail': 'There was an error in the connection, make sure that the connection with the bedroom light is working.'
            },
            'turn off': {
                'expected': 'LED2 OFF',
                'success': 'The bedroom light is off!',
                'fail': 'There was an error in the connection, make sure that the connection with the bedroom light is working.'
            }
        }

        if cmd not in command_map:
            return 'Invalid command.'

        cmd_info = command_map[cmd]

        try:
            arduino.reset_input_buffer()  # Clear any old data
            arduino.write((cmd.strip() + '\n').encode('utf-8'))
            time.sleep(0.5)

            timeout = time.time() + 2  # 2-second timeout
            while time.time() < timeout:
                if arduino.in_waiting:
                    response = arduino.readline().decode('utf-8', errors='ignore').strip()
                    print("Arduino:", response)

                    if response == cmd_info['expected']:
                        return cmd_info['success']
                    elif response == "Seni anlayamadım.":
                        return "Invalid command."
                    else:
                        return cmd_info['fail']

            return 'No response from Arduino. Check the connection.'
        except Exception as e:
            return f"Error communicating with Arduino: {e}"

    def logout(self):
        result = messagebox.askyesno("Logout", "Are you sure you want to logout?")
        if result:
            # Save chat history before logout
            save_chat_history(self.current_email)

            # Clear current user data
            self.current_user = None
            self.current_email = ''

            # Return to welcome screen
            self.show_welcome_screen()

    def show_welcome_screen(self):
        self.clear_window()
        bg_img = self.draw_background()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        center_y = 800 // 2
        spacing = 70

        tk.Label(
            self.current_window,
            text="Astra AI", font=("Lato", 28, "bold"),
            bg=BG_COLOR, fg=TEXT_COLOR
        ).place(relx=0.5, y=center_y - spacing * 2, anchor="center")

        tk.Label(
            self.current_window,
            text="Unlock the power of AI assistants",
            font=("Lato", 20, "bold"), bg=BG_COLOR, fg=TEXT_COLOR
        ).place(relx=0.5, y=center_y - spacing, anchor="center")

        tk.Label(
            self.current_window,
            text="See. Hear. Understand. Astra AI is your\nvoice-powered everyday companion.",
            font=SUBTITLE_FONT, bg=BG_COLOR, fg=PLACEHOLDER_COLOR, justify="center"
        ).place(relx=0.5, y=center_y, anchor="center")

        self.create_auth_button(y=center_y + spacing, button_type="sign_in").place(relx=0.5, anchor="center")
        tk.Label(
            self.current_window, text="OR", font=("Lato", 12, "bold"),
            bg=BG_COLOR, fg=PLACEHOLDER_COLOR
        ).place(relx=0.5, y=center_y + spacing * 1.9, anchor="center")
        self.create_auth_button(y=center_y + spacing * 2.8, button_type="sign_up").place(relx=0.5, anchor="center")

    def show_login_screen(self):
        self.clear_window()
        bg_img = self.draw_background()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(self.current_window, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img
        back_label.place(x=10, y=10)
        back_label.bind("<Button-1>", lambda e: self.show_welcome_screen())

        form_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        form_frame.place(relx=0.5, rely=0.5, anchor="center")

        tk.Label(form_frame, text="Sign In", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR).pack(pady=(0, 20))
        tk.Label(form_frame, text="Welcome back! We missed you.", font=SUBTITLE_FONT, bg=BG_COLOR,
                 fg=PLACEHOLDER_COLOR).pack(pady=(0, 20))

        tk.Label(form_frame, text="Email", font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR, anchor="w",
                 justify="left").pack(fill='x', padx=5)
        email_entry = ctk.CTkEntry(form_frame, placeholder_text="Enter your email", width=350, height=45,
                                   font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR,
                                   text_color=TEXT_COLOR, placeholder_text_color=PLACEHOLDER_COLOR)
        email_entry.pack(pady=(5, 20))

        tk.Label(form_frame, text="Password", font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR, anchor="w",
                 justify="left").pack(fill='x', padx=5)
        pw_frame = tk.Frame(form_frame, bg=BG_COLOR)
        pw_frame.pack(pady=(5, 20))
        password_entry = ctk.CTkEntry(pw_frame, placeholder_text="Enter your password", width=350, height=45,
                                      font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR,
                                      text_color=TEXT_COLOR, placeholder_text_color=PLACEHOLDER_COLOR, show="●")
        password_entry.pack(side="left")

        eye_img = ImageTk.PhotoImage(Image.open(EYE_ICON_PATH).resize((20, 20)))
        eye_off_img = ImageTk.PhotoImage(Image.open(EYE_OFF_ICON_PATH).resize((20, 20)))
        show_pw = [False]

        eye_button = tk.Label(pw_frame, image=eye_img, bg=BG_COLOR, cursor="hand2")
        eye_button.image = eye_img
        eye_button.place(in_=password_entry, relx=1.0, x=-10, rely=0.5, anchor="e")
        eye_button.bind("<Button-1>",
                        lambda e: self.toggle_password(password_entry, eye_button, show_pw, eye_img, eye_off_img))

        remember_var = tk.IntVar()
        options_frame = tk.Frame(form_frame, bg=BG_COLOR)
        options_frame.pack(fill="x", pady=(0, 20))

        remember_check = ctk.CTkCheckBox(
            options_frame,
            text="Remember me",
            variable=remember_var,
            font=("Lato", 12),
            text_color=PRIMARY_COLOR,
            fg_color=PRIMARY_COLOR,
            hover_color="#2673D9",
            checkbox_height=18,
            checkbox_width=18,
            corner_radius=4
        )
        remember_check.pack(side="left")

        forget_label = tk.Label(
            options_frame,
            text="Forget password?",
            font=("Lato", 10),
            bg=BG_COLOR,
            fg=PRIMARY_COLOR,
            cursor="hand2"
        )
        forget_label.pack(side="right")
        forget_label.bind("<Button-1>", lambda e: self.show_forget_password_screen())

        def handle_login():
            email = email_entry.get().strip().lower()
            password = password_entry.get().strip()
            if not email or not password:
                messagebox.showerror("Input Error", "Email and password cannot be empty.")
                return
            user = self.accounts_ref.child(self.sanitize_email(email)).get()
            if user and user["Password"] == password:
                if remember_var.get():
                    self.save_credentials(email, password)
                else:
                    self.remove_credentials()
                self.current_user = user
                self.current_email = email
                self.show_home_screen()
            else:
                self.remove_credentials()
                messagebox.showerror("Login Failed", "Incorrect email or password.")

        ctk.CTkButton(form_frame, text="SIGN IN", command=handle_login,
                      width=300, height=45, font=("Lato", 16, "bold"),
                      fg_color=PRIMARY_COLOR, corner_radius=25, text_color="#FFFFFF").pack(pady=(0, 20))

        signup_frame = tk.Frame(form_frame, bg=BG_COLOR)
        signup_frame.pack()
        tk.Label(signup_frame, text="Don't have an account?", font=("Lato", 10), bg=BG_COLOR, fg=TEXT_COLOR).pack(
            side="left")
        signup_label = tk.Label(signup_frame, text="Sign Up", font=("Lato", 10), bg=BG_COLOR, fg=PRIMARY_COLOR,
                                cursor="hand2")
        signup_label.pack(side="left", padx=(5, 0))

        signup_label.bind("<Button-1>", lambda e: self.show_signup_screen())

        creds = self.load_credentials()
        if creds:
            remember_var.set(1)
            email_entry.insert(0, creds["email"])
            password_entry.insert(0, creds["password"])

    def show_signup_screen(self):
        self.clear_window()
        bg_img = self.draw_background()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(self.current_window, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img
        back_label.place(x=10, y=10)
        back_label.bind("<Button-1>", lambda e: self.show_welcome_screen())

        form_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        elements = []

        title_label = tk.Label(form_frame, text="Sign Up", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR)
        elements.append((title_label, {'pady': (10, 20)}))

        # Create entries
        name_label, name_entry_pack, name_entry = self.add_entry(form_frame, "Name", "Enter your full name")
        email_label, email_entry_pack, email_entry = self.add_entry(form_frame, "Email", "Enter your email")
        pw_label, pw_entry_pack, password_entry = self.add_entry(form_frame, "Password", "Create a password", show="●")
        confirm_label, confirm_entry_pack, confirm_entry = self.add_entry(form_frame, "Confirm Password",
                                                                          "Re-enter your password",
                                                                          show="●")
        work_label, work_entry_pack, work_entry = self.add_entry(form_frame, "Work", "Enter your profession")

        elements.extend([name_label, name_entry_pack, email_label, email_entry_pack,
                         pw_label, pw_entry_pack, confirm_label, confirm_entry_pack,
                         work_label, work_entry_pack])

        birth_label = tk.Label(form_frame, text="Birthdate", font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR,
                               anchor="w")
        birthdate_frame = tk.Frame(form_frame, bg=BG_COLOR)

        year_entry = ctk.CTkEntry(birthdate_frame, width=80, height=45, font=SUBTITLE_FONT, corner_radius=15,
                                  fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                  placeholder_text="YYYY", placeholder_text_color=PLACEHOLDER_COLOR)

        month_var = tk.StringVar()
        month_dropdown = ctk.CTkComboBox(birthdate_frame, values=[
            "January", "February", "March", "April", "May", "June",
            "July", "August", "September", "October", "November", "December"
        ], variable=month_var, width=150, height=45, font=SUBTITLE_FONT, corner_radius=15,
                                         fg_color=BG_COLOR, text_color=TEXT_COLOR, dropdown_fg_color=BG_COLOR,
                                         dropdown_text_color=TEXT_COLOR, dropdown_hover_color=PRIMARY_COLOR,
                                         button_color=PRIMARY_COLOR, button_hover_color=PRIMARY_COLOR)
        month_dropdown.set("Month")

        day_var = tk.StringVar()
        day_dropdown = ctk.CTkComboBox(birthdate_frame, values=[str(i) for i in range(1, 32)],
                                       variable=day_var, width=100, height=45, font=SUBTITLE_FONT, corner_radius=15,
                                       fg_color=BG_COLOR, text_color=TEXT_COLOR, dropdown_fg_color=BG_COLOR,
                                       dropdown_text_color=TEXT_COLOR, dropdown_hover_color=PRIMARY_COLOR,
                                       button_color=PRIMARY_COLOR, button_hover_color=PRIMARY_COLOR)
        day_dropdown.set("Day")

        def validate_year(event=None):
            text = year_entry.get()
            filtered = ''.join(filter(str.isdigit, text))[:4]
            if text != filtered:
                year_entry.delete(0, tk.END)
                year_entry.insert(0, filtered)

        def update_days(*args):
            selected_month = month_var.get()
            if selected_month == "Month":
                return

            days_in_month = {
                "January": 31, "February": 29, "March": 31, "April": 30,
                "May": 31, "June": 30, "July": 31, "August": 31,
                "September": 30, "October": 31, "November": 30, "December": 31
            }

            max_days = days_in_month.get(selected_month, 31)
            new_day_values = [str(i) for i in range(1, max_days + 1)]
            day_dropdown.configure(values=new_day_values)

            current_day = day_var.get()
            if current_day.isdigit() and int(current_day) > max_days:
                day_var.set("Day")

        year_entry.bind('<KeyRelease>', validate_year)
        month_var.trace('w', update_days)

        elements.extend([
            (birth_label, {'anchor': 'w', 'fill': 'x'}),
            (birthdate_frame, {'pady': (5, 20)})
        ])

        gender_label = tk.Label(form_frame, text="Gender", font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR,
                                anchor="w")
        gender_frame = tk.Frame(form_frame, bg=BG_COLOR)
        gender_var = tk.StringVar()
        gender_dropdown = ctk.CTkComboBox(gender_frame, values=["Male", "Female"], variable=gender_var,
                                          width=350, height=45, font=("Lato", 14), corner_radius=15,
                                          fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                          dropdown_fg_color=BG_COLOR, dropdown_text_color=TEXT_COLOR,
                                          dropdown_hover_color=PRIMARY_COLOR,
                                          button_color=PRIMARY_COLOR, button_hover_color=PRIMARY_COLOR)
        gender_dropdown.set("Select Gender")

        elements.extend([
            (gender_label, {'anchor': 'w', 'fill': 'x'}),
            (gender_frame, {'pady': (5, 20)})
        ])

        signup_button = ctk.CTkButton(form_frame, text="SIGN UP", width=300, height=45, font=("Lato", 16, "bold"),
                                      fg_color=PRIMARY_COLOR, corner_radius=25, text_color="#FFFFFF")
        elements.append((signup_button, {'pady': (0, 10)}))

        signin_frame = tk.Frame(form_frame, bg=BG_COLOR)
        signin_text = tk.Label(signin_frame, text="Already have an account? ", font=("Lato", 10), bg=BG_COLOR,
                               fg=TEXT_COLOR)
        signin_label = tk.Label(signin_frame, text="Sign In", font=("Lato", 10), bg=BG_COLOR, fg=PRIMARY_COLOR,
                                cursor="hand2")
        elements.append((signin_frame, {'pady': (0, 10)}))

        form_frame.place(relx=0.5, rely=0.5, anchor="center")
        for widget, kwargs in elements:
            widget.pack(**kwargs)

        eye_img = ImageTk.PhotoImage(Image.open(EYE_ICON_PATH).resize((20, 20)))
        eye_off_img = ImageTk.PhotoImage(Image.open(EYE_OFF_ICON_PATH).resize((20, 20)))
        show_pw = [False]
        show_confirm_pw = [False]
        eye_button = tk.Label(form_frame, image=eye_img, bg=BG_COLOR, cursor="hand2")
        confirm_eye_button = tk.Label(form_frame, image=eye_img, bg=BG_COLOR, cursor="hand2")

        eye_button.place(in_=password_entry, relx=1.0, x=-10, rely=0.5, anchor="e")
        eye_button.bind("<Button-1>",
                        lambda e: self.toggle_password(password_entry, eye_button, show_pw, eye_img, eye_off_img))
        confirm_eye_button.place(in_=confirm_entry, relx=1.0, x=-10, rely=0.5, anchor="e")
        confirm_eye_button.bind("<Button-1>", lambda e: self.toggle_confirm_password(confirm_entry, confirm_eye_button,
                                                                                     show_confirm_pw, eye_img,
                                                                                     eye_off_img))

        year_entry.pack(side="left", padx=(0, 5))
        month_dropdown.pack(side="left", padx=(0, 5))
        day_dropdown.pack(side="left")
        gender_dropdown.pack(side="left")

        signin_text.pack(side="left")
        signin_label.pack(side="left")
        signin_label.bind("<Button-1>", lambda e: self.show_login_screen())

        def on_sign_up():
            email = email_entry.get().strip().lower()
            name = name_entry.get().strip()
            password = password_entry.get().strip()
            confirm_password = confirm_entry.get().strip()
            work = work_entry.get().strip()
            year_text = year_entry.get().strip()
            month_text = month_var.get()
            day_text = day_var.get()
            gender = gender_var.get()

            if not all([email, name, password, confirm_password]) or gender == "Select Gender":
                messagebox.showerror("Missing Fields", "Please fill in all required fields (Work is optional).")
                return

            birthdate, birthdate_error = self.validate_birthdate(year_text, month_text, day_text)
            if not birthdate:
                messagebox.showerror("Invalid Birthdate", birthdate_error)
                return

            if self.validate_email(email) == 'error1':
                messagebox.showerror("Invalid Email", "Invalid email format.")
                return
            elif self.validate_email(email) == 'error2':
                messagebox.showerror("Email Exists", "This email is already registered.")
                return

            if self.validate_name(name):
                messagebox.showerror("Invalid Name", "Only letters, numbers, dashes, or underscores allowed.")
                return

            if self.validate_password(password, confirm_password) == 'error1':
                messagebox.showerror("Weak Password",
                                     "Password must include upper, lower, digit, and special character.")
                return
            elif self.validate_password(password, confirm_password) == 'error2':
                messagebox.showerror("Password Mismatch", "Passwords do not match.")
                return

            otp = str(random.randint(100000, 999999))
            self.send_otp_email(email, otp)
            self.otp_data = {
                "email": email,
                "name": name,
                "password": password,
                "birthdate": birthdate,
                "work": work,
                "gender": gender,
                "otp": otp
            }
            self.show_verification_screen(from_screen="signup")

        signup_button.configure(command=on_sign_up)

    def show_verification_screen(self, from_screen: str = "signup") -> None:
        self.otp_data = getattr(self, "otp_data", {})

        default_otp_data = {
            # Core verification fields
            "otp": str(random.randint(100_000, 999_999)),
            "email": "",
            # Resend / cooldown bookkeeping
            "cooldown": 30,  # seconds between resend attempts
            "resend_count": 0,  # how many resends we have used
            "can_resend": False,  # becomes True when countdown reaches 0
            # Wrong‑code attempts
            "attempts": 3,  # how many wrong codes are allowed
            # Extra fields needed after a successful verify
            "name": "", "password": "", "birthdate": "",
            "gender": "", "work": "", "old_email": ""
        }
        for k, v in default_otp_data.items():
            self.otp_data.setdefault(k, v)

        # If the OTP was just generated by the defaults, send it now so the
        # user really *does* have that code in their inbox.
        if not self.otp_data.get("_already_emailed"):
            self.send_otp_email(self.otp_data["email"], self.otp_data["otp"])
            self.otp_data["_already_emailed"] = True

        # ------------------------------------------------------------------
        # 2)  Build the UI
        # ------------------------------------------------------------------
        self.clear_window()

        # Background
        bg_img = self.draw_background()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img  # keep a reference!
        bg_label.place(relwidth=1, relheight=1)

        # Back arrow
        arrow_img = ImageTk.PhotoImage(
            Image.open(BACK_ARROW_ICON_PATH).resize((25, 25))
        )
        back_label = tk.Label(
            self.current_window,
            image=arrow_img,
            bg=BG_COLOR,
            cursor="hand2"
        )
        back_label.image = arrow_img
        back_label.place(x=10, y=10)

        if from_screen == "signup":
            back_label.bind("<Button-1>", lambda e: self.show_signup_screen())
        elif from_screen == "forgot":
            back_label.bind("<Button-1>", lambda e: self.show_forget_password_screen())
        elif from_screen == "edit_profile":
            back_label.bind("<Button-1>", lambda e: self.show_edit_profile_screen())

        # Form frame
        form_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        form_frame.place(relx=0.5, rely=0.5, anchor="center")

        tk.Label(
            form_frame, text="Verify Code",
            font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR
        ).pack(pady=(0, 20))

        tk.Label(
            form_frame,
            text="Enter the verification code sent to your email",
            font=SUBTITLE_FONT, bg=BG_COLOR, fg=PLACEHOLDER_COLOR
        ).pack(pady=(0, 20))

        # OTP entry
        otp_entry = ctk.CTkEntry(
            form_frame, placeholder_text="Enter Code", width=300, height=45,
            font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR,
            text_color=TEXT_COLOR, placeholder_text_color=PLACEHOLDER_COLOR
        )
        otp_entry.pack(pady=(5, 20))

        # ------------------ Resend link + countdown -----------------------
        resend_var = tk.StringVar()
        resend_link = tk.Label(
            form_frame, textvariable=resend_var,
            font=("Lato", 9), bg=BG_COLOR, fg=PRIMARY_COLOR
        )
        resend_link.pack()

        def update_resend_link(enabled: bool) -> None:
            """Adjust the resend link text/appearance based on state."""
            left = 2 - self.otp_data["resend_count"]
            if left <= 0:
                resend_link.pack_forget()
            elif enabled:
                resend_var.set("Resend OTP")
                resend_link.config(fg=PRIMARY_COLOR, cursor="hand2")
            else:
                resend_var.set(
                    f"Resend OTP in {self.otp_data['cooldown']}s ({left} left)"
                )
                resend_link.config(fg=PLACEHOLDER_COLOR, cursor="arrow")

        def countdown(t: int) -> None:
            """Recursive one‑second countdown, disabling/enabling resend."""
            if self.otp_data["resend_count"] >= 2:
                resend_link.pack_forget()
                return

            if t > 0:
                resend_var.set(
                    f"Resend OTP in {t}s ({2 - self.otp_data['resend_count']} left)"
                )
                resend_link.config(fg=PLACEHOLDER_COLOR, cursor="arrow")
                self.otp_data["can_resend"] = False
                self.current_window.after(1000, countdown, t - 1)
            else:
                self.otp_data["can_resend"] = True
                update_resend_link(True)

        def resend_otp() -> None:
            """Handle “Resend OTP” clicks."""
            if not self.otp_data["can_resend"]:
                return
            if self.otp_data["resend_count"] >= 2:
                resend_link.pack_forget()
                return

            # Generate and send a new OTP
            self.otp_data["otp"] = str(random.randint(100_000, 999_999))
            self.send_otp_email(self.otp_data["email"], self.otp_data["otp"])

            # Update resend bookkeeping
            self.otp_data["resend_count"] += 1
            self.otp_data["can_resend"] = False
            update_resend_link(False)
            countdown(self.otp_data["cooldown"])

            messagebox.showinfo("Sent", "A new code has been sent to your email.")

        resend_link.bind("<Button-1>", lambda e: resend_otp())

        # ------------------ Submit / Verify button ------------------------
        def submit_otp() -> None:
            """Check the user‑entered code and proceed accordingly."""
            if otp_entry.get().strip() == self.otp_data["otp"]:
                # ------------------- SUCCESS ---------------------------
                if from_screen == "signup":
                    key = self.sanitize_email(self.otp_data["email"])
                    self.accounts_ref.child(key).set({
                        "Name": self.otp_data["name"],
                        "Password": self.otp_data["password"],
                        "Birthdate": self.otp_data["birthdate"],
                        "Gender": self.otp_data["gender"],
                        "Work": self.otp_data["work"],
                        "preferences": "none"
                    })
                    messagebox.showinfo("Success", "Account created.")
                    self.show_login_screen()

                elif from_screen == "forgot":
                    self.show_create_new_password_screen(from_s="forget password")

                elif from_screen == "edit_profile":
                    old_email = self.otp_data["old_email"]
                    new_email = self.otp_data["email"]
                    new_name = self.otp_data["name"]
                    new_work = self.otp_data["work"]

                    old_key = self.sanitize_email(old_email)
                    new_key = self.sanitize_email(new_email)

                    record = self.accounts_ref.child(old_key).get() or {}
                    record.update({"Name": new_name, "Work": new_work, "Email": new_email, "preferences": self.otp_data.get("preferences", "")})

                    self.accounts_ref.child(new_key).set(record)
                    self.accounts_ref.child(old_key).delete()

                    # Rename profile picture
                    old_pic = f"../Data/Profile Pic/{old_email}.jpg"
                    new_pic = f"../Data/Profile Pic/{new_email}.jpg"
                    if os.path.exists(old_pic):
                        if os.path.exists(new_pic):
                            os.remove(new_pic)
                        os.rename(old_pic, new_pic)

                    # Rename chat history files
                    history_dir = "../Data/History"
                    for filename in os.listdir(history_dir):
                        if filename.startswith(old_email) and filename.endswith(".txt"):
                            old_path = os.path.join(history_dir, filename)
                            new_filename = filename.replace(old_email, new_email, 1)
                            new_path = os.path.join(history_dir, new_filename)
                            try:
                                os.rename(old_path, new_path)
                            except Exception as err:
                                print(f"Failed to rename history file {filename}: {err}")

                    self.current_email = new_email
                    self.current_user = record
                    messagebox.showinfo("Saved", "Profile updated.")
                    self.show_main_profile_screen()

            else:
                # ------------------ FAILURE ----------------------------
                self.otp_data["attempts"] -= 1
                if self.otp_data["attempts"] <= 0:
                    messagebox.showerror("Failed", "Too many incorrect attempts.")
                    self.show_login_screen()
                else:
                    messagebox.showerror(
                        "Incorrect",
                        f"Wrong code. Attempts left: {self.otp_data['attempts']}"
                    )

        ctk.CTkButton(
            form_frame, text="Verify", command=submit_otp,
            width=300, height=45, font=("Lato", 14, "bold"),
            fg_color=PRIMARY_COLOR, corner_radius=25, text_color="#FFFFFF"
        ).pack(pady=(20, 10))

        # Show “Resend in …” immediately and start the first countdown.
        update_resend_link(False)
        countdown(self.otp_data["cooldown"])

    def show_forget_password_screen(self):
        self.clear_window()
        bg_img = self.draw_background()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(self.current_window, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img
        back_label.place(x=10, y=10)
        back_label.bind("<Button-1>", lambda e: self.show_login_screen())

        form_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        form_frame.place(relx=0.5, rely=0.5, anchor="center")

        tk.Label(form_frame, text="Verification", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR).pack(pady=(0, 10))
        tk.Label(form_frame, text="Email", font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR, anchor="w").pack(
            fill='x', padx=5)
        email_entry = ctk.CTkEntry(form_frame, placeholder_text="example@gmail.com", width=350, height=45,
                                   font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR,
                                   text_color=TEXT_COLOR, placeholder_text_color=PLACEHOLDER_COLOR)
        email_entry.pack(pady=(5, 30))

        def proceed_to_otp():
            email = email_entry.get().strip().lower()
            if not email or email == "example@gmail.com":
                messagebox.showerror("Error", "Please enter your email address.")
                return

            if self.validate_email(email) == 'error1':
                messagebox.showerror("Invalid Email", "Invalid email format.")
                return

            sanitized_email = self.sanitize_email(email)
            user_data = self.accounts_ref.child(sanitized_email).get()

            if not user_data:
                messagebox.showerror("Email Not Found", "This email is not registered in our system.")
                return

            otp = str(random.randint(100000, 999999))
            self.otp_data = {
                'email': email,
                'user_data': user_data,
                'otp': otp,
                'time_sent': time.time(),
                'resend_count': 0,
                'attempts': 3,
                'cooldown': 60
            }

            self.send_otp_email(email, otp)
            self.show_verification_screen(from_screen="forgot")

        submit_button = ctk.CTkButton(
            form_frame,
            text="Next",
            width=300,
            height=45,
            font=("Lato", 16, "bold"),
            fg_color=PRIMARY_COLOR,
            corner_radius=25,
            text_color="#FFFFFF",
            command=proceed_to_otp
        )
        submit_button.pack(pady=(0, 20))

        back_frame = tk.Frame(form_frame, bg=BG_COLOR)
        back_frame.pack()

    def show_create_new_password_screen(self, from_s='main profile'):
        self.clear_window()
        bg_img = self.draw_background()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(self.current_window, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img
        back_label.place(x=10, y=10)
        if from_s == 'main profile':
            back_label.bind("<Button-1>", lambda e: self.show_main_profile_screen())
        else:
            back_label.bind("<Button-1>", lambda e: self.show_forget_password_screen())

        form_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        form_frame.place(relx=0.5, rely=0.5, anchor="center")

        tk.Label(form_frame, text="Create New Password", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR).pack(pady=(0, 20))

        pw_frame = tk.Frame(form_frame, bg=BG_COLOR)
        pw_frame.pack(pady=(10, 20))

        tk.Label(pw_frame, text="Password", font=TEXT_FONT, bg=BG_COLOR, fg=TEXT_COLOR, anchor="w").pack(fill='x',
                                                                                                         padx=5)

        new_pass_entry = ctk.CTkEntry(
            pw_frame, placeholder_text="Enter your new password", width=350, height=45,
            font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR, text_color=TEXT_COLOR,
            placeholder_text_color=PLACEHOLDER_COLOR, show="●"
        )
        new_pass_entry.pack(side="left")

        confirm_frame = tk.Frame(form_frame, bg=BG_COLOR)
        confirm_frame.pack(pady=(10, 20))

        tk.Label(confirm_frame, text="Confirm Password", font=("Lato", 10, "bold"), bg=BG_COLOR, fg=TEXT_COLOR,
                 anchor="w").pack(
            fill='x', padx=5)

        confirm_pass_entry = ctk.CTkEntry(
            confirm_frame, placeholder_text="Re-enter your new password", width=350, height=45,
            font=("Lato", 14), corner_radius=15, fg_color=BG_COLOR, text_color=TEXT_COLOR,
            placeholder_text_color=PLACEHOLDER_COLOR, show="●"
        )
        confirm_pass_entry.pack(side="left")

        eye_img = ImageTk.PhotoImage(Image.open(EYE_ICON_PATH).resize((20, 20)))
        eye_off_img = ImageTk.PhotoImage(Image.open(EYE_OFF_ICON_PATH).resize((20, 20)))
        show_pw = [False]
        show_confirm_pw = [False]

        eye_button = tk.Label(pw_frame, image=eye_img, bg=BG_COLOR, cursor="hand2")
        eye_button.image = eye_img
        eye_button.place(in_=new_pass_entry, relx=1.0, x=-10, rely=0.5, anchor="e")
        eye_button.bind("<Button-1>",
                        lambda e: self.toggle_password(new_pass_entry, eye_button, show_pw, eye_img, eye_off_img))

        confirm_eye_button = tk.Label(confirm_frame, image=eye_img, bg=BG_COLOR, cursor="hand2")
        confirm_eye_button.image = eye_img
        confirm_eye_button.place(in_=confirm_pass_entry, relx=1.0, x=-10, rely=0.5, anchor="e")
        confirm_eye_button.bind("<Button-1>",
                                lambda e: self.toggle_confirm_password(confirm_pass_entry, confirm_eye_button,
                                                                       show_confirm_pw, eye_img, eye_off_img))

        def reset_password():
            new_password = new_pass_entry.get().strip()
            confirm_password = confirm_pass_entry.get().strip()

            if new_password in ["", "Enter your new password"] or confirm_password in ["",
                                                                                       "Re-enter your new password"]:
                messagebox.showerror("Error", "Please fill in both fields.")
                return

            if self.validate_password(new_password, confirm_password) == 'error1':
                messagebox.showerror("Weak Password",
                                     "Password must include upper, lower, digit, and special character.")
                return
            elif self.validate_password(new_password, confirm_password) == 'error2':
                messagebox.showerror("Password Mismatch", "Passwords do not match.")
                return

            if new_password == self.otp_data['user_data']['Password']:
                messagebox.showerror("Same Password", "New password must be different from the old password.")
                return

            sanitized_email = self.sanitize_email(self.otp_data['email'].lower())
            self.accounts_ref.child(sanitized_email).update({"Password": new_password})
            messagebox.showinfo("Success", "Password updated successfully!")
            self.show_login_screen()

        ctk.CTkButton(
            form_frame, text="Create New Password", width=300, height=45,
            font=("Lato", 16, "bold"), fg_color=PRIMARY_COLOR, corner_radius=25,
            text_color="#FFFFFF", command=reset_password
        ).pack(pady=(20, 10))

    def show_home_screen(self):
        self.clear_window()
        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        # === Profile Section ===
        email = self.current_email
        profile_path = f"../Data/Profile Pic/{email}.jpg"
        if not os.path.exists(profile_path):
            profile_path = default_image_path

        if os.path.exists(profile_path):
            size = 45
            img = Image.open(profile_path).convert("RGBA")
            zoom_factor = 1.5
            w, h = img.size
            crop_box = ((w - w // zoom_factor) // 2, (h - h // zoom_factor) // 2)
            cropped_img = img.crop(
                (crop_box[0], crop_box[1], crop_box[0] + w // zoom_factor, crop_box[1] + h // zoom_factor))
            profile_img = cropped_img.resize((size, size), Image.LANCZOS)

            mask = Image.new("L", (size, size), 0)
            ImageDraw.Draw(mask).ellipse((0, 0, size, size), fill=255)
            circular_profile = Image.new("RGBA", (size, size))
            circular_profile.paste(profile_img, (0, 0), mask=mask)

            profile_photo = ImageTk.PhotoImage(circular_profile)
            bg_color = self.get_gradient_color_at(30)

            profile_label = tk.Label(self.current_window, image=profile_photo, bg=bg_color, cursor="hand2")
            profile_label.image = profile_photo
            profile_label.place(x=312, y=30)
            profile_label.bind("<Button-1>", lambda e: self.show_main_profile_screen())

            name = self.current_user.get("Name", "User")
            tk.Label(
                self.current_window,
                text=f"Welcome back, {name}",
                font=("Lato", 14, "bold"),
                bg=bg_color,
                fg=TEXT_COLOR
            ).place(x=312 + size + 15, y=38)

        self.create_gradient_border_button(x=900, y=30)

        # === Feature Cards ===
        start_x, start_y = 312, 110
        spacing = 260

        self.create_feature_card(
            x=start_x,
            y=start_y,
            icon_path=CHAT_PATH,
            title="Chat With Astra",
            subtitle="Begin a fresh conversation\nwith Astra anytime.",
            button_text="Chat",
            command=self.show_chat_screen
        )

        self.create_feature_card(
            x=start_x + spacing,
            y=start_y,
            icon_path="../Data/UI/Speak.png",
            title="Talk With Astra",
            subtitle="Your intelligent assistant,\nalways ready to help.",
            button_text="Talk",
            command=self.show_talk_screen
        )

        self.create_feature_card(
            x=start_x + spacing * 2,
            y=start_y,
            icon_path=HOME_PATH,
            title="Smart Home Control",
            subtitle="Manage lights, devices\n& more with Astra.",
            button_text="Control",
            command=lambda: self.show_smart_home_screen()
        )

        # === History Section ===
        history_x = 312
        tk.Label(self.current_window, text="History", font=("Lato", 16, "bold"),
                 fg=TEXT_COLOR, bg=HEADER_BG).place(x=history_x, y=405)
        view_all_label = tk.Label(self.current_window, text="View all", font=("Lato", 10),
                                  fg=PRIMARY_COLOR, bg=HEADER_BG, cursor="hand2")
        view_all_label.place(x=history_x + 680, y=410)
        view_all_label.bind("<Button-1>", lambda e: self.show_history_screen())

        history_folder = "../Data/History"
        history_items = []

        if os.path.exists(history_folder):
            files = [f for f in os.listdir(history_folder) if f.endswith(".txt") and ',' in f]
            dated_files = []

            for file in files:
                filename = os.path.splitext(file)[0]
                parts = filename.split(",", 2)
                if len(parts) < 3:
                    continue
                raw_email = parts[0].strip()
                raw_datetime = parts[1].strip()
                raw_title = parts[2].strip()
                if raw_email != self.current_email:
                    continue
                try:
                    parsed_dt = datetime.strptime(raw_datetime, "%Y-%m-%d %I-%M %p")
                    dated_files.append((parsed_dt, raw_title, file))
                except ValueError:
                    continue

            dated_files.sort(reverse=True, key=lambda x: x[0])

            for dt, raw_title, file in dated_files[:5]:
                formatted_dt = dt.strftime("%Y-%m-%d, %I:%M %p")
                clean_title = raw_title.replace("_", " ")
                full_path = os.path.join(history_folder, file)
                history_items.append((clean_title, formatted_dt, full_path))

        for i, (title, timestamp, path) in enumerate(history_items):
            self.create_history_item(history_x, 450 + i * 70, title, timestamp, path, from_home=True)

    def show_talk_screen(self):
        self.clear_window()
        self.setup_ui()
        self.setup_video()
        self.check_queue()

        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(self.current_window, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img
        back_label.place(x=10, y=10)
        back_label.lift()
        back_label.bind("<Button-1>",
                        lambda e: [self.stop_talk_screen_resources(), save_chat_history(self.current_email),
                                   self.show_home_screen()])

        name = self.current_user.get("Name", "")
        birthdate = self.current_user.get("Birthdate", "")
        gender = self.current_user.get("Gender", "")
        work = self.current_user.get("Work", "")

        def safe_gui_update(action, *args):
            gui_queue.put((action, *args))

        preferences = self.current_user.get("preferences", "none")
        if preferences == '': preferences = 'none'

        sys_msg = (
            'You are a multi-model AI voice assistant. Your user may or may not have attached a photo for context '
            '(either a screenshot or a webcam capture). Any photo has already been processed '
            'into a highly detailed text prompt that will be attached to their transcribed voice prompt. Generate '
            'the most useful and factual response possible, carefully considering all previous generated text in '
            'your response before  adding new tokens to the response. Do not expect or request images, just use '
            'the context if added. Use all of the context of this conversation so your response is relevant to '
            'the conversation. Make your responses clear and concise, avoiding any verbosity.'
            'also do not make your answers too long unless you was asked to.'
            'additional information: you were created by 7 students in the Egyptian Russian University'
            'the name of these students are (Nasser, Youssef, Muhammed, Kirollos, Malak, Sara, and Hoor).'
            f'and these are some information about the user his name is: {name}, birthdate: {birthdate}, gender: {gender}, occupation: {work}'
            f'and this is the user\'s preferences that you should consider your answer (if it is none ignore this): {preferences}.'
            'and now we are in a graduation project discussion and you are the project that we are discussing the name of the doctors that '
            'are discussing us are Dr.Saeed, Dr.Mohammed Ali, and Dr.Ahmed Moawad. Do not talk about the discussion topic unless you where asked about it, or asked where are we right now.'
            'make sure to not say anything about this additional information unless you was asked about it.'
            'common questions and the answers: how can I attach an Image: unfortunately you can not attach an Image here, you can do this only in the chat section.'
        )

        convo = [{'role': 'system', 'content': sys_msg}]

        generation_config = {
            'temperature': 0.7,
            'top_p': 1,
            'top_k': 1,
            'max_output_tokens': 2048
        }

        safety_settings = [
            {
                'category': 'HARM_CATEGORY_HARASSMENT',
                'threshold': "BLOCK_NONE"
            },
            {
                'category': 'HARM_CATEGORY_HATE_SPEECH',
                'threshold': "BLOCK_NONE"
            },
            {
                'category': 'HARM_CATEGORY_SEXUALLY_EXPLICIT',
                'threshold': "BLOCK_NONE"
            },
            {
                'category': 'HARM_CATEGORY_DANGEROUS_CONTENT',
                'threshold': "BLOCK_NONE"
            },
        ]

        model = genai.GenerativeModel('gemini-1.5-flash-latest', generation_config=generation_config,
                                      safety_settings=safety_settings)

        FFMPEG_PATH = r"C:\ffmpeg\bin"
        if FFMPEG_PATH not in os.environ["PATH"]:
            os.environ["PATH"] += os.pathsep + FFMPEG_PATH

        source = sr.Microphone()
        recognizer = sr.Recognizer()

        recognizer.energy_threshold = 10000
        recognizer.dynamic_energy_threshold = False
        recognizer.pause_threshold = 1.5

        async def text_to_speech(text, voice="en-US-JennyNeural", output_file="../Data/output.mp3"):
            communicate = edge_tts.Communicate(text, voice)
            await communicate.save(output_file)
            safe_gui_update("update_status", "Astra is speaking...")

        def play_audio(file_path):
            global audio_playing, audio_interrupt

            def _play():
                global audio_playing, audio_interrupt
                audio_playing = True
                pygame.mixer.init(frequency=44100, size=-16, channels=2, buffer=512)

                try:
                    pygame.mixer.music.load(file_path)
                    pygame.mixer.music.play()
                    while pygame.mixer.music.get_busy():
                        if audio_interrupt:
                            pygame.mixer.music.stop()
                            break
                        pygame.time.Clock().tick(10)
                        self.root.update()
                except Exception as e:
                    print(f"[ERROR] An error occurred: {e}")
                finally:
                    audio_playing = False
                    audio_interrupt = False
                    pygame.mixer.quit()
                    safe_gui_update("update_status", f"Say '{wake_word[0]}' followed by your command")

            threading.Thread(target=_play, daemon=True).start()

        def groq_prompt(prompt, img_context):
            safe_gui_update("update_status", "Processing your request...")
            if img_context:
                prompt = f'USER PROMPT: {prompt}\n\n  IMAGE CONTEXT: {img_context}'
            convo.append({'role': 'user', 'content': prompt})
            chat_completion = groq_client.chat.completions.create(messages=convo, model='llama-3.3-70b-versatile')
            response = chat_completion.choices[0].message
            convo.append(response)

            return response.content

        def web_cam_capture():
            web_cam = cv2.VideoCapture(0)
            if not web_cam.isOpened():
                safe_gui_update("update_status", "Error: The camera did not open successfully.")
                return False

            time.sleep(2)
            for _ in range(5):
                ret, frame = web_cam.read()

            ret, frame = web_cam.read()
            if ret:
                path = '../Data/webcam.jpg'
                cv2.imwrite(path, frame)
            else:
                safe_gui_update("update_status", "Error: Failed to capture image from webcam.")

            web_cam.release()
            cv2.destroyAllWindows()
            return ret

        def vision_prompt(prompt, photo_path):
            img = Image.open(photo_path)
            prompt = (
                'You are the vision analysis AI that provides semantic meaning from images to provide context '
                'to send to another AI that will create a response to the user. Do not respond as the AI assistant '
                'to the user. Instead take the user prompt input and try to extract all meaning from the photo '
                'relevant to the user prompt. Then generate as much as objective data about the image for the AI '
                f'assistant who will respond to the user. \nUSER PROMPT: {prompt}'
            )
            response = model.generate_content([prompt, img])
            return response.text

        def wav_to_text(audio_path):
            segments = base_model.transcribe(audio_path, language='en', task='transcribe')

            return segments['text']

        def start_listening():
            with source as s:
                recognizer.adjust_for_ambient_noise(s, duration=2)
            safe_gui_update("update_status", f"Say '{wake_word[0]}' followed by command")
            recognizer.listen_in_background(source, callback)

        def extract_prompt(transcribed_text, wake_word):
            for word in wake_word:
                pattern = rf'\b{re.escape(word)}[\s,.?!]*([A-Za-z0-9].*)'
                match = re.search(pattern, transcribed_text, re.IGNORECASE)
                if match:
                    return match.group(1).strip()
            return None

        def handle_news_confirmation(prompt_text):
            global current_news_links
            # Check if user wants to open news articles
            if any(word in prompt_text.lower() for word in ['yes', 'yeah', 'sure', 'open', 'please']):
                if current_news_links:
                    response = "Opening the news articles for you..."
                    log_chat(prompt_text, response)

                    # Open each news link in browser
                    for link in current_news_links:
                        webbrowser.open(link)

                    voice = "en-US-JennyNeural"
                    output_file = "../Data/output.mp3"
                    asyncio.run(text_to_speech(response, voice, output_file))
                    play_audio(output_file)
                else:
                    response = "Sorry, I don't have any news links to open right now."
                    log_chat(prompt_text, response)

                    voice = "en-US-JennyNeural"
                    output_file = "../Data/output.mp3"
                    asyncio.run(text_to_speech(response, voice, output_file))
                    play_audio(output_file)
            else:
                response = "Alright, let me know if you want anything else!"
                log_chat(prompt_text, response)

                voice = "en-US-JennyNeural"
                output_file = "../Data/output.mp3"
                asyncio.run(text_to_speech(response, voice, output_file))
                play_audio(output_file)

        def callback(recognizer, audio):
            import time
            prompt_audio_path = '../Data/command.wav'
            with open(prompt_audio_path, 'wb') as f:
                f.write(audio.get_wav_data())

            prompt_text = wav_to_text(prompt_audio_path)

            global audio_interrupt, audio_playing, current_news_links

            # If the assistant is currently speaking, interrupt
            clean_prompt = extract_prompt(prompt_text, wake_word)
            if clean_prompt:
                # If speaking, interrupt only if wake word is detected
                if audio_playing:
                    audio_interrupt = True
                    time.sleep(0.5)
            else:
                # No wake word, ignore input even if assistant is speaking
                return

            if clean_prompt:
                # Check if we're in news confirmation mode
                if current_news_links:
                    handle_news_confirmation(clean_prompt)
                    current_news_links = []  # Reset news links after handling
                    return

                safe_gui_update("update_status", f"Processing: {clean_prompt}")
                call = self.function_call(clean_prompt)

                if 'extract clipboard' in call:
                    paste = self.get_clipboard_text()
                    clean_prompt = f'{clean_prompt}\n\n TEXT COPIED: {paste}'
                    visual_context = None
                elif 'take screenshot' in call:
                    self.take_screenshot()
                    visual_context = vision_prompt(prompt=clean_prompt, photo_path='../Data/screenshot.jpg')
                elif 'capture webcam' in call:
                    web_cam_capture()
                    visual_context = vision_prompt(prompt=clean_prompt, photo_path='../Data/webcam.jpg')
                elif 'tell time' in call:
                    time_result = self.tell_time()
                    response = f'The time is: {time_result}'
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'tell date' in call:
                    date_result = self.tell_date()
                    response = f'The date is: {date_result}'
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'tell weather' in call:
                    weather = self.tell_weather()
                    response = weather
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'tell news' in call:
                    news, links = self.tell_news()
                    response = f"{news}\n\nWould you like to read about them?"
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'play song' in call:
                    pattern = r'play song\s+\{?(.+?)\}?$'
                    song = re.search(pattern, call)
                    if song:
                        song = song.group(1)
                    response = self.play_song(song)
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'play video' in call:
                    pattern = r'play video\s+\{?(\w+)\}?'
                    vid = re.search(pattern, call)
                    if vid:
                        vid = vid.group(1)

                    response = self.play_video(vid)
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'search on' in call:
                    pattern = r'search on\s+\{?(\w+)\}?'
                    ser = re.search(pattern, call)
                    if ser:
                        ser = ser.group(1)
                    response = self.search(ser)
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'turn on bath' in call:
                    command = self.send_command('turn on John')
                    response = f"{command}"
                    print(response)
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'turn off bath' in call:
                    command = self.send_command('turn off John')
                    response = f"{command}"
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'turn on bed' in call:
                    command = self.send_command('turn on')
                    response = f"{command}"
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                elif 'turn off bed' in call:
                    command = self.send_command('turn off')
                    response = f"{command}"
                    log_chat(clean_prompt, response)
                    clean_prompt = None
                    visual_context = None
                else:
                    visual_context = None

                if clean_prompt is not None:
                    response = groq_prompt(prompt=clean_prompt, img_context=visual_context)
                    log_chat(clean_prompt, response)
                    voice = "en-US-JennyNeural"
                    output_file = "../Data/output.mp3"

                    # Run async TTS function in the event loop
                    asyncio.run(text_to_speech(response, voice, output_file))
                    play_audio(output_file)
                else:
                    voice = "en-US-JennyNeural"
                    output_file = "../Data/output.mp3"
                    asyncio.run(text_to_speech(response, voice, output_file))
                    play_audio(output_file)

        # Start the application
        def run_app():
            if not os.path.exists('../Data'):
                os.makedirs('../Data')

            start_listening()
            self.root.mainloop()

        run_app()

    def show_chat_screen(self):
        self.clear_window()
        self.stop_talk_screen_resources()

        name = self.current_user.get("Name", "")
        birthdate = self.current_user.get("Birthdate", "")
        gender = self.current_user.get("Gender", "")
        work = self.current_user.get("Work", "")

        attached_photo_path = None
        image_refs = []
        waiting_for_news_response = False
        current_news_links = []

        preferences = self.current_user.get("preferences", "none")
        if preferences == '': preferences = 'none'

        sys_msg = (
            'You are a multi-model AI text based assistant. Your user may or may not have attached a photo for context '
            '(either a screenshot or a webcam capture or just a regular photo). Any photo has already been processed '
            'into a highly detailed text prompt that will be attached to their transcribed voice prompt. Generate '
            'the most useful and factual response possible, carefully considering all previous generated text in '
            'your response before adding new tokens to the response. Do not expect or request images, just use '
            'the context if added. Use all of the context of this conversation so your response is relevant to '
            'the conversation. Make your responses clear and concise, avoiding any verbosity.'
            'additional information: that your name is Astra and you were created by 7 students in the Egyptian Russian University'
            'the name of these students are (Nasser, Youssef, Muhammed, Kirollos, Malak, Sara, and Hoor).'
            f'and these are some information about the user his name is: {name}, birthdate: {birthdate}, gender: {gender}, occupation: {work}'
            f'and this is the user\'s preferences that you should consider your answer (if it is none ignore this): {preferences}.'
            'and now we are in a graduation project discussion and you are the project that we are discussing, the name of the doctors that '
            'are discussing us are Dr.Saeed, Dr.Mohammed Ali, and Dr.Ahmed Moawad. Do not talk about the discussion topic unless you where asked about it, '
            'or asked where are we right now. make sure to not say anything about this additional information unless you was asked about it.'
        )

        convo = [{'role': 'system', 'content': sys_msg}]

        generation_config = {
            'temperature': 0.7,
            'top_p': 1,
            'top_k': 1,
            'max_output_tokens': 2048
        }

        safety_settings = [
            {
                'category': 'HARM_CATEGORY_HARASSMENT',
                'threshold': "BLOCK_NONE"
            },
            {
                'category': 'HARM_CATEGORY_HATE_SPEECH',
                'threshold': "BLOCK_NONE"
            },
            {
                'category': 'HARM_CATEGORY_SEXUALLY_EXPLICIT',
                'threshold': "BLOCK_NONE"
            },
            {
                'category': 'HARM_CATEGORY_DANGEROUS_CONTENT',
                'threshold': "BLOCK_NONE"
            },
        ]

        model = genai.GenerativeModel('gemini-1.5-flash-latest', generation_config=generation_config,
                                      safety_settings=safety_settings)

        # Create main frame
        chat_main_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        chat_main_frame.pack(fill=tk.BOTH, expand=True)

        # Header frame setup
        header_frame = tk.Frame(chat_main_frame, bg=BG_COLOR)
        header_frame.pack(fill=tk.X, pady=(0, 20))

        # Configure 3 columns for proper layout: back arrow | title | time
        header_frame.columnconfigure(0, weight=1)
        header_frame.columnconfigure(1, weight=1)
        header_frame.columnconfigure(2, weight=1)

        # Load back arrow image
        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))

        # Back arrow on the left
        back_label = tk.Label(header_frame, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img  # Keep a reference
        back_label.grid(row=0, column=0, sticky="w", padx=(10, 0))
        back_label.bind("<Button-1>",
                        lambda e: [self.stop_talk_screen_resources(), save_chat_history(self.current_email),
                                   self.show_home_screen()])

        # Title in the center
        title_label = tk.Label(
            header_frame,
            text="Chat With Astra",
            font=TITLE_FONT,
            fg=PRIMARY_COLOR,
            bg=BG_COLOR
        )
        title_label.grid(row=0, column=1)

        # Time label on the right
        def get_current_time():
            return time.strftime("%I:%M %p")

        time_label = tk.Label(
            header_frame,
            text=get_current_time(),
            font=("Lato", 10),
            fg=PLACEHOLDER_COLOR,
            bg=BG_COLOR
        )
        time_label.grid(row=0, column=2, sticky="e", padx=(0, 10))

        # Auto-update the time every minute
        def update_time():
            current_time = get_current_time()
            time_label.config(text=current_time)
            self.time_label_update_job = self.root.after(60000, update_time)

        update_time()

        # Chat display
        chat_frame = tk.Frame(chat_main_frame, bg=BG_COLOR)
        chat_frame.pack(fill=tk.BOTH, expand=True)

        chat_display = tk.Text(
            chat_frame,
            wrap=tk.WORD,
            font=("Lato", 12),
            bg=BG_COLOR,
            fg=TEXT_COLOR,
            insertbackground=TEXT_COLOR,
            padx=20,
            pady=20,
            state='disabled',
            highlightthickness=0,
            borderwidth=0
        )
        chat_display.pack(fill=tk.BOTH, expand=True)
        chat_display.bind("<MouseWheel>", lambda e: chat_display.yview_scroll(int(-1 * (e.delta / 120)), "units"))

        # Input area
        input_frame = tk.Frame(chat_main_frame, bg=BG_COLOR)
        input_frame.pack(fill=tk.X, pady=(20, 0))

        # Load icons
        try:
            image_icon = ctk.CTkImage(light_image=Image.open(IMAGE_PATH), size=(24, 24))
            send_icon = ctk.CTkImage(light_image=Image.open(SEND_PATH), size=(24, 24))
        except:
            # Fallback if icons aren't found
            image_icon = None
            send_icon = None

        # Attach photo button
        attach_button = ctk.CTkButton(
            input_frame,
            image=image_icon,
            text="",
            width=40,
            height=35,
            corner_radius=6,
            fg_color=BG_COLOR,
            hover_color=BG_COLOR,
            command=lambda: attach_photo()
        )
        attach_button.pack(side=tk.LEFT, padx=(10, 5))

        # Message entry
        message_entry = ctk.CTkEntry(
            input_frame,
            placeholder_text="Ask me anything...",
            width=800,
            height=40,
            font=("Lato", 12),
            corner_radius=20,
            fg_color=BG_COLOR,
            text_color=TEXT_COLOR,
            placeholder_text_color=PLACEHOLDER_COLOR
        )
        message_entry.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(5, 5))
        message_entry.bind("<Return>", lambda e: send_message())

        # Send button
        send_button = ctk.CTkButton(
            input_frame,
            image=send_icon,
            text="",
            width=40,
            height=35,
            corner_radius=6,
            fg_color=PRIMARY_COLOR,
            command=lambda: send_message()
        )
        send_button.pack(side=tk.RIGHT, padx=(5, 10))

        # Photo label
        photo_label = tk.Label(
            input_frame,
            text="",
            font=("Lato", 8),
            fg=PRIMARY_COLOR,
            bg=BG_COLOR,
            anchor=tk.W
        )
        photo_label.pack(side=tk.LEFT, padx=(5, 0))

        # Status bar
        status_bar = tk.Label(
            chat_main_frame,
            text="Ready",
            font=("Lato", 8),
            fg=PLACEHOLDER_COLOR,
            bg=BG_COLOR,
            anchor=tk.W
        )
        status_bar.pack(fill=tk.X, side=tk.BOTTOM)

        # Initialize data folder
        if not os.path.exists('../Data'):
            os.makedirs('../Data')

        def add_message(sender, message, is_user, image_path=None):
            chat_display.config(state='normal')

            # Tag configurations
            chat_display.tag_configure('user_name', justify='right', foreground=PRIMARY_COLOR,
                                       font=("Lato", 12, "bold"), lmargin1=200)
            chat_display.tag_configure('user_msg', justify='right', foreground=TEXT_COLOR,
                                       font=("Lato", 12), lmargin1=200)
            chat_display.tag_configure('user_time', justify='right', foreground=PLACEHOLDER_COLOR,
                                       font=("Lato", 8), lmargin1=200)

            chat_display.tag_configure('bot_name', justify='left', foreground=PRIMARY_COLOR,
                                       font=("Lato", 12, "bold"), rmargin=200)
            chat_display.tag_configure('bot_msg', justify='left', foreground=TEXT_COLOR,
                                       font=("Lato", 12), rmargin=200)
            chat_display.tag_configure('bot_time', justify='left', foreground=PLACEHOLDER_COLOR,
                                       font=("Lato", 8), rmargin=200)

            # Insert text
            tag_prefix = 'user' if is_user else 'bot'
            chat_display.insert(tk.END, f"{sender}:\n", f'{tag_prefix}_name')
            chat_display.insert(tk.END, f"{message}\n", f'{tag_prefix}_msg')

            # Insert image if provided
            if image_path:
                try:
                    image = Image.open(image_path)
                    image.thumbnail((200, 200))
                    tk_image = ImageTk.PhotoImage(image)
                    image_refs.append(tk_image)  # Keep reference

                    image_tag = f"{tag_prefix}_image_{len(image_refs)}"
                    chat_display.tag_configure(image_tag, justify=tag_prefix)
                    chat_display.insert(tk.END, "\n", image_tag)
                    chat_display.image_create(tk.END, image=tk_image)
                    chat_display.insert(tk.END, "\n", image_tag)
                except Exception as e:
                    print(f"Error displaying image: {e}")

            chat_display.insert(tk.END, f"{get_current_time()}\n\n", f'{tag_prefix}_time')

            chat_display.config(state='disabled')
            chat_display.see(tk.END)

            # Use shared history function
            if sender in ["You", "Astra"]:
                if is_user:
                    log_chat(message, "")
                else:
                    log_chat("", message)

        def attach_photo():
            nonlocal attached_photo_path  # Declare nonlocal here

            filetypes = (
                ('Image files', '*.jpg *.jpeg *.png'),
                ('All files', '*.*')
            )

            filename = filedialog.askopenfilename(
                title='Select an image',
                initialdir='/',
                filetypes=filetypes
            )

            if filename:
                try:
                    # Copy the image to our data folder
                    destination = "../Data/attached_photo.jpg"
                    with Image.open(filename) as img:
                        img.convert('RGB').save(destination, quality=85)

                    attached_photo_path = destination
                    short_name = os.path.basename(filename)[:15] + (
                        "..." if len(os.path.basename(filename)) > 15 else "")
                    photo_label.config(text=f"📷 {short_name}")
                except Exception as e:
                    status_bar.config(text=f"Error loading image: {str(e)}")

        def send_message(event=None):
            nonlocal attached_photo_path, waiting_for_news_response, current_news_links

            message = message_entry.get()
            if message and message.strip():
                add_message("You", message, is_user=True)

                # Show photo preview in chat if attached
                if attached_photo_path:
                    short_name = os.path.basename(attached_photo_path)
                    chat_display.config(state='normal')
                    chat_display.insert(tk.END, f"📷 Attachment: {short_name}\n", 'user_msg')
                    chat_display.config(state='disabled')
                    chat_display.see(tk.END)

                message_entry.delete(0, tk.END)
                process_message(message)
                photo_label.config(text="")
                attached_photo_path = None

        def process_message(message):
            nonlocal attached_photo_path, waiting_for_news_response, current_news_links

            status_bar.config(text="Processing...")
            self.root.update()

            call = self.function_call(message)
            visual_context = None
            prompt = message

            # Check if this is a response to the news question
            if waiting_for_news_response:
                waiting_for_news_response = False  # Reset the flag
                user_response = message.lower()

                # Check if user wants to read the news
                if any(word in user_response for word in ['yes', 'ok', 'sure', 'yeah', 'yep', 'please']):
                    add_message("Astra", "Opening the news articles for you...", is_user=False)
                    for link in current_news_links:
                        webbrowser.open(link)
                else:
                    add_message("Astra", "Alright, let me know if you want anything else!", is_user=False)

                status_bar.config(text="Ready")
                return  # Exit without further processing

            if attached_photo_path:
                visual_context = vision_prompt(prompt=message, photo_path=attached_photo_path)

            elif 'extract clipboard' in call:
                paste = self.get_clipboard_text()
                if paste:
                    prompt = f'{message}\n\n CLIPBOARD CONTENT: {paste}'
                else:
                    add_message("Astra", "You didn't copy any text.", is_user=False)
                    status_bar.config(text="Ready")
                    return
            elif 'take screenshot' in call:
                self.take_screenshot()
                visual_context = vision_prompt(prompt=message, photo_path='../Data/screenshot.jpg')
            elif 'capture webcam' in call:
                web_cam_capture()
                visual_context = vision_prompt(prompt=message, photo_path='../Data/webcam.jpg')
            elif attached_photo_path:
                visual_context = vision_prompt(prompt=message, photo_path=attached_photo_path)
            elif 'tell time' in call:
                time_str = self.tell_time()
                add_message("Astra", f"The time is: {time_str}", is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'tell date' in call:
                date_str = self.tell_date()
                add_message("Astra", f"The date is: {date_str}", is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'tell weather' in call:
                weather_str = self.tell_weather()
                add_message("Astra", f"{weather_str}", is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'tell news' in call:
                news_summary, news_links = self.tell_news()
                add_message("Astra", f"{news_summary}\n\nWould you like to read about them?", is_user=False)
                current_news_links = news_links  # Store the links
                waiting_for_news_response = True  # Set the flag
                return  # Exit without further processing
            elif 'play song' in call:
                pattern = r'play song\s+\{?(\w+)\}?'
                song = re.search(pattern, call)
                if song:
                    song = song.group(1)

                r = self.play_song(song)
                add_message("Astra", r, is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'play video' in call:
                pattern = r'play video\s+\{?(\w+)\}?'
                vid = re.search(pattern, call)
                if vid:
                    vid = vid.group(1)

                r = self.play_video(vid)
                add_message("Astra", r, is_user=False)
                status_bar.config(text="Ready")
            elif 'search on' in call:
                pattern = r'search on\s+\{?(\w+)\}?'
                ser = re.search(pattern, call)
                if ser:
                    ser = ser.group(1)
                r = self.search(ser)
                add_message("Astra", r, is_user=False)
                status_bar.config(text="Ready")
            elif 'turn on bath' in call:
                command = self.send_command('turn on John')
                add_message("Astra", command, is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'turn off bath' in call:
                command = self.send_command('turn off John')
                add_message("Astra", command, is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'turn on bed' in call:
                command = self.send_command('turn on')
                add_message("Astra", command, is_user=False)
                status_bar.config(text="Ready")
                return
            elif 'turn off bed' in call:
                command = self.send_command('turn off')
                add_message("Astra", command, is_user=False)
                status_bar.config(text="Ready")
                return

            if prompt is not None:
                response = groq_prompt(prompt=prompt, img_context=visual_context)
                add_message("Astra", response, is_user=False)

            status_bar.config(text="Ready")

        def groq_prompt(prompt, img_context):
            if img_context:
                prompt = f'USER PROMPT: {prompt}\n\nIMAGE CONTEXT: {img_context}'
            convo.append({'role': 'user', 'content': prompt})
            chat_completion = groq_client.chat.completions.create(messages=convo, model='llama-3.3-70b-versatile')
            response = chat_completion.choices[0].message
            convo.append(response)
            return response.content

        def web_cam_capture():
            web_cam = cv2.VideoCapture(0)
            if not web_cam.isOpened():
                add_message("update_status", "Error: The camera did not open successfully.")
                return False

            time.sleep(2)
            for _ in range(5):
                ret, frame = web_cam.read()

            ret, frame = web_cam.read()
            if ret:
                path = '../Data/webcam.jpg'
                cv2.imwrite(path, frame)
            else:
                add_message("update_status", "Error: Failed to capture image from webcam.")

            web_cam.release()
            cv2.destroyAllWindows()
            return ret

        def vision_prompt(prompt, photo_path):
            img = Image.open(photo_path)
            prompt = (
                'You are the vision analysis AI that provides semantic meaning from images to provide context '
                'to send to another AI that will create a response to the user. Do not respond as the AI assistant '
                'to the user. Instead take the user prompt input and try to extract all meaning from the photo '
                'relevant to the user prompt. Then generate as much as objective data about the image for the AI '
                f'assistant who will respond to the user. \nUSER PROMPT: {prompt}'
            )
            response = model.generate_content([prompt, img])
            return response.text

        # Welcome message
        add_message("Astra", "Hi there! How can I help you today?", is_user=False)

    def show_history_screen(self):
        self.clear_window()

        # Background
        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        # Back arrow to home
        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(self.current_window, image=arrow_img, bg=self.get_gradient_color_at(20), cursor="hand2")
        back_label.image = arrow_img
        back_label.place(x=10, y=10)
        back_label.bind("<Button-1>", lambda e: self.show_home_screen())

        # Title
        tk.Label(
            self.current_window,
            text="History",
            font=TITLE_FONT,
            fg=PRIMARY_COLOR,
            bg=self.get_gradient_color_at(60)
        ).place(relx=0.5, y=60, anchor="center")

        history_folder = "../Data/History"
        history_items = []

        if os.path.exists(history_folder):
            files = [f for f in os.listdir(history_folder) if f.endswith(".txt") and ',' in f]
            dated_files = []

            for file in files:
                filename = os.path.splitext(file)[0]
                parts = filename.split(",", 2)
                if len(parts) < 3:
                    continue
                raw_email = parts[0].strip()
                raw_datetime = parts[1].strip()
                raw_title = parts[2].strip()
                if raw_email != self.current_email:
                    continue
                try:
                    parsed_dt = datetime.strptime(raw_datetime, "%Y-%m-%d %I-%M %p")
                    dated_files.append((parsed_dt, raw_title, file))
                except ValueError:
                    continue

            dated_files.sort(reverse=True, key=lambda x: x[0])

            for dt, raw_title, file in dated_files[:10]:
                formatted_dt = dt.strftime("%Y-%m-%d, %I:%M %p")
                clean_title = raw_title.replace("_", " ")
                full_path = os.path.join(history_folder, file)
                history_items.append((clean_title, formatted_dt, full_path))

        start_x = 312
        start_y = 100
        spacing = 70
        for i, (title, timestamp, path) in enumerate(history_items):
            self.create_history_item(start_x, start_y + i * spacing, title, timestamp, path, from_home=False)

    def show_history_chat_screen(self, filepath, from_home=False):
        self.clear_window()

        # Background
        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        # Main container
        chat_main_frame = tk.Frame(self.current_window, bg=BG_COLOR)
        chat_main_frame.pack(fill=tk.BOTH, expand=True)

        # Header
        header_frame = tk.Frame(chat_main_frame, bg=BG_COLOR)
        header_frame.pack(fill=tk.X, pady=(0, 20))
        header_frame.columnconfigure((0, 1, 2), weight=1)

        arrow_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
        back_label = tk.Label(header_frame, image=arrow_img, bg=BG_COLOR, cursor="hand2")
        back_label.image = arrow_img
        back_label.grid(row=0, column=0, sticky="w", padx=(10, 0))
        back_label.bind("<Button-1>", lambda e: self.show_home_screen() if from_home else self.show_history_screen())

        # Title
        title_label = tk.Label(
            header_frame,
            text="Chat History",
            font=TITLE_FONT,
            fg=PRIMARY_COLOR,
            bg=BG_COLOR
        )
        title_label.grid(row=0, column=1)

        # Time label
        def get_current_time():
            return time.strftime("%I:%M %p")

        time_label = tk.Label(
            header_frame,
            text=get_current_time(),
            font=("Lato", 10),
            fg=PLACEHOLDER_COLOR,
            bg=BG_COLOR
        )
        time_label.grid(row=0, column=2, sticky="e", padx=(0, 10))

        def update_time():
            time_label.config(text=get_current_time())
            self.root.after(60000, update_time)

        update_time()

        # Chat display
        chat_frame = tk.Frame(chat_main_frame, bg=BG_COLOR)
        chat_frame.pack(fill=tk.BOTH, expand=True)

        chat_display = tk.Text(
            chat_frame,
            wrap=tk.WORD,
            font=("Lato", 12),
            bg=BG_COLOR,
            fg=TEXT_COLOR,
            insertbackground=TEXT_COLOR,
            padx=20,
            pady=20,
            state='normal',
            highlightthickness=0,
            borderwidth=0
        )
        chat_display.pack(fill=tk.BOTH, expand=True)
        chat_display.bind("<MouseWheel>", lambda e: chat_display.yview_scroll(int(-1 * (e.delta / 120)), "units"))

        # Tag styles
        chat_display.tag_configure('user_name', justify='right', foreground=PRIMARY_COLOR, font=("Lato", 12, "bold"),
                                   lmargin1=200)
        chat_display.tag_configure('user_msg', justify='right', foreground=TEXT_COLOR, font=("Lato", 12), lmargin1=200)
        chat_display.tag_configure('user_time', justify='right', foreground=PLACEHOLDER_COLOR, font=("Lato", 8),
                                   lmargin1=200)

        chat_display.tag_configure('bot_name', justify='left', foreground=PRIMARY_COLOR, font=("Lato", 12, "bold"),
                                   rmargin=200)
        chat_display.tag_configure('bot_msg', justify='left', foreground=TEXT_COLOR, font=("Lato", 12), rmargin=200)
        chat_display.tag_configure('bot_time', justify='left', foreground=PLACEHOLDER_COLOR, font=("Lato", 8),
                                   rmargin=200)

        # Load and display chat content
        try:
            with open(filepath, 'r', encoding='utf-8') as f:
                lines = [line.strip() for line in f if line.strip()]

            chat_display.config(state='normal')
            i = 0
            while i < len(lines):
                line = lines[i]

                if line.startswith("Chat started at"):
                    chat_display.insert(tk.END, line + "\n\n", "bot_time")

                elif "] You:" in line:
                    time_part = line.split(']')[0][1:]
                    message = line.split("You:", 1)[1].strip()
                    if not message:
                        i += 1
                        continue
                    chat_display.insert(tk.END, "You:\n", "user_name")
                    chat_display.insert(tk.END, f"{message}\n", "user_msg")
                    chat_display.insert(tk.END, f"{time_part}\n\n", "user_time")

                elif "] Astra:" in line:
                    time_part = line.split(']')[0][1:]
                    message = line.split("Astra:", 1)[1].strip()
                    if not message:
                        i += 1
                        continue
                    chat_display.insert(tk.END, "Astra:\n", "bot_name")
                    chat_display.insert(tk.END, f"{message}\n", "bot_msg")
                    chat_display.insert(tk.END, f"{time_part}\n\n", "bot_time")

                else:
                    chat_display.insert(tk.END, line + "\n")

                i += 1

            chat_display.config(state='disabled')
            chat_display.see(tk.END)

        except Exception as e:
            chat_display.insert(tk.END, f"Error loading chat history:\n{e}", "bot_msg")

    def show_main_profile_screen(self):
        self.clear_window()

        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        if os.path.exists(BACK_ARROW_ICON_PATH):
            arrow_img = ImageTk.PhotoImage(
                Image.open(BACK_ARROW_ICON_PATH).resize((25, 25))
            )
            back_label = tk.Label(
                self.current_window,
                image=arrow_img,
                bg=self.get_gradient_color_at(30),
                cursor="hand2"
            )
            back_label.image = arrow_img
            back_label.place(x=30, y=20)
            back_label.bind("<Button-1>", lambda e: self.show_home_screen())

        email = self.current_email
        profile_path = f"../Data/Profile Pic/{email}.jpg"
        if not os.path.exists(profile_path):
            profile_path = default_image_path

        if os.path.exists(profile_path):
            size = 120
            img = Image.open(profile_path).convert("RGBA")

            w, h = img.size
            m = min(w, h)
            left = (w - m) // 2
            top = (h - m) // 2
            img = img.crop((left, top, left + m, top + m)).resize((size, size), Image.LANCZOS)

            mask = Image.new("L", (size, size), 0)
            ImageDraw.Draw(mask).ellipse((0, 0, size, size), fill=255)
            circular = Image.new("RGBA", (size, size))
            circular.paste(img, (0, 0), mask=mask)

            profile_photo = ImageTk.PhotoImage(circular)
            profile_label = tk.Label(
                self.current_window,
                image=profile_photo,
                bg=self.get_gradient_color_at(120),
            )
            profile_label.image = profile_photo
            profile_label.place(x=(1366 - size) // 2, y=50)

        name = self.current_user.get("Name", "User")
        tk.Label(
            self.current_window,
            text=name,
            font=("Lato", 28, "bold"),
            bg=self.get_gradient_color_at(180),
            fg=TEXT_COLOR
        ).place(relx=0.5, y=210, anchor="center")

        tk.Label(
            self.current_window,
            text=email,
            font=("Lato", 14),
            bg=self.get_gradient_color_at(230),
            fg=PLACEHOLDER_COLOR
        ).place(relx=0.5, y=245, anchor="center")

        # ----------------------------------------------------
        # Helper – one option card
        # ----------------------------------------------------
        card_width, card_height = 600, 70
        spacing = 20
        options_start_y = 300  # top edge of first card

        def create_profile_option(
                y_pos: int,
                icon_color: str,
                icon_text: str,
                title: str,
                command_func,
                icon_path: str | None = None):

            x_pos = (1366 - card_width) // 2
            icon_size = 40
            icon_x = 25
            icon_y = (card_height - icon_size) // 2

            canvas = tk.Canvas(
                self.current_window,
                width=card_width,
                height=card_height,
                bg=self.get_gradient_color_at(y_pos + card_height // 2),
                highlightthickness=0
            )
            canvas.place(x=x_pos, y=y_pos)

            # white rounded rectangle
            self.draw_rounded_rectangle(canvas, 0, 0, card_width, card_height, 20, "#ffffff")

            # ---- ICON AREA ----------------------------------------------------
            canvas.create_oval(
                icon_x, icon_y,
                icon_x + icon_size, icon_y + icon_size,
                fill=icon_color, outline=icon_color
            )

            if icon_path and os.path.exists(icon_path):
                raw = Image.open(icon_path).convert("RGBA").resize((24, 24), Image.LANCZOS)
                bmp = ImageTk.PhotoImage(raw)
                canvas.image = bmp  # prevent GC
                canvas.create_image(
                    icon_x + icon_size // 2,
                    icon_y + icon_size // 2,
                    image=bmp,
                    anchor="center"
                )
            else:
                canvas.create_text(
                    icon_x + icon_size // 2,
                    icon_y + icon_size // 2,
                    text=icon_text,
                    font=("Lato", 16, "bold"),
                    fill="white",
                    anchor="center"
                )

            # Title text
            canvas.create_text(
                80, card_height // 2,
                text=title,
                font=("Lato", 16, "bold"),
                fill=TEXT_COLOR,
                anchor="w"
            )

            # Chevron
            canvas.create_text(
                card_width - 30, card_height // 2,
                text=">",
                font=("Lato", 18, "bold"),
                fill=PLACEHOLDER_COLOR,
                anchor="center"
            )

            # Hover & click
            canvas.bind("<Enter>", lambda e: canvas.config(cursor="hand2"))
            canvas.bind("<Leave>", lambda e: canvas.config(cursor=""))
            canvas.bind("<Button-1>", lambda e: command_func())

            return canvas

        options = [
            {
                "icon_color": "#EBE6EC",
                "icon_text": "",
                "icon_path": "../Data/UI/pen.png",
                "title": "Edit Profile",
                "command": self.show_edit_profile_screen
            },
            {
                "icon_color": "#FCF8DF",
                "icon_text": "",
                "icon_path": "../Data/UI/padlock.png",
                "title": "Change Password",
                "command": self.show_create_new_password_screen
            },
            {
                "icon_color": "#E8F5FE",
                "icon_text": "",
                "icon_path": "../Data/UI/setting.png",
                "title": "Settings",
                "command": self.show_settings_screen
            },
            {
                "icon_color": "#DEF8EF",
                "icon_text": "",
                "icon_path": "../Data/UI/question-sign.png",
                "title": "Help & Support",
                "command": self.show_help_support_screen
            },
            {
                "icon_color": "#FFEDED",
                "icon_text": "",
                "icon_path": "../Data/UI/logout.png",
                "title": "Logout",
                "command": self.logout
            }
        ]

        for i, opt in enumerate(options):
            y = options_start_y + i * (card_height + spacing)
            create_profile_option(
                y,
                opt["icon_color"],
                opt["icon_text"],
                opt["title"],
                opt["command"],
                icon_path=opt["icon_path"]
            )

    def show_edit_profile_screen(self):
        self.clear_window()
        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        if os.path.exists(BACK_ARROW_ICON_PATH):
            back_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
            lbl = tk.Label(self.current_window, image=back_img,
                           bg=self.get_gradient_color_at(30), cursor="hand2")
            lbl.image = back_img
            lbl.place(x=30, y=20)
            lbl.bind("<Button-1>", lambda _e: self.show_main_profile_screen())

        user = self.current_user or {}
        old_email = self.current_email
        old_name = user.get("Name", "")
        old_work = user.get("Work", "")
        old_pref = user.get("preferences", "")

        pic_dir = "../Data/Profile Pic"
        old_pic_path = f"{pic_dir}/{old_email}.jpg"
        if not os.path.exists(old_pic_path):
            old_pic_path = default_image_path

        def pick_new_pic(_=None):
            fp = filedialog.askopenfilename(title="Choose a profile picture",
                                            filetypes=[("Image files", "*.jpg;*.jpeg;*.png;*.gif;*.bmp")])
            if fp:
                dest = f"{pic_dir}/{self.current_email}.jpg"
                try:
                    shutil.copyfile(fp, dest)
                    messagebox.showinfo("Updated", "Profile picture updated.")
                    self.show_edit_profile_screen()
                except Exception as exc:
                    messagebox.showerror("Error", f"Failed to update image:\n{exc}")

        size = 120
        img = Image.open(old_pic_path).convert("RGBA")
        w, h = img.size
        m = min(w, h)
        img = img.crop(((w - m) // 2, (h - m) // 2, (w + m) // 2, (h + m) // 2)).resize((size, size), Image.LANCZOS)
        mask = Image.new("L", (size, size), 0)
        ImageDraw.Draw(mask).ellipse((0, 0, size, size), fill=255)
        circ = Image.new("RGBA", (size, size))
        circ.paste(img, (0, 0), mask=mask)
        avatar = ImageTk.PhotoImage(circ)
        av_lbl = tk.Label(self.current_window, image=avatar, bg=self.get_gradient_color_at(120), cursor="hand2")
        av_lbl.image = avatar
        av_lbl.place(x=(1366 - size) // 2, y=50)
        av_lbl.bind("<Button-1>", pick_new_pic)

        frm = tk.Frame(self.current_window, bg=self.get_gradient_color_at(250))
        frm.place(relx=0.5, y=220, anchor="n")

        ENTRY_W, ENTRY_H, RAD = 350, 45, 15

        def add_field(label, placeholder):
            tk.Label(frm, text=label, font=TEXT_FONT, fg=TEXT_COLOR,
                     bg=frm["bg"], anchor="w").pack(fill="x", padx=5)
            e = ctk.CTkEntry(frm, width=ENTRY_W, height=ENTRY_H, corner_radius=RAD, font=("Lato", 12),
                             fg_color="#FFFFFF", text_color=TEXT_COLOR,
                             placeholder_text=placeholder, placeholder_text_color=PLACEHOLDER_COLOR)
            e.pack(pady=(5, 20))
            return e

        name_ent = add_field("Full Name", placeholder=f"{old_name}")
        email_ent = add_field("Email", placeholder=f"{old_email}")
        work_ent = add_field("Work", placeholder=f"{old_work}")

        # Preferences field as multi‑line, matching rounded style
        tk.Label(frm, text="Preferences", font=TEXT_FONT, fg=TEXT_COLOR,
                 bg=frm["bg"], anchor="w").pack(fill="x", padx=5)
        pref_txt = ctk.CTkTextbox(
            frm,
            width=ENTRY_W,
            height=ENTRY_H * 2,  # double height
            corner_radius=RAD,
            font=("Lato", 12),
            fg_color="#FFFFFF",
            text_color=TEXT_COLOR,
            wrap="word",
            border_width=2,
            border_color="gray50"
        )
        if old_pref:
            pref_txt.insert("0.0", old_pref)
        pref_txt.pack(pady=(5, 20))

        def save_changes():
            new_name = name_ent.get().strip() or old_name
            new_email = email_ent.get().strip().lower() or old_email
            new_work = work_ent.get().strip() or old_work
            new_pref = pref_txt.get("1.0", "end").strip()

            email_changed = new_email != old_email
            if email_changed:
                result = self.validate_email(new_email)
                if result == 'error1':
                    messagebox.showerror("Invalid", "Email format is invalid.")
                    return
                if result == 'error2':
                    messagebox.showerror("Exists", "This email is already registered.")
                    return

                otp = str(random.randint(100000, 999999))
                sent = self.send_otp_email(new_email, otp)
                if not sent:
                    return

                self.otp_data = {
                    "otp": otp,
                    "email": new_email,
                    "name": new_name,
                    "work": new_work,
                    "old_email": old_email,
                    "preferences": new_pref,
                    "resend_count": 0,
                    "attempts": 3,
                    "cooldown": 30,
                    "can_resend": False
                }
                self.show_verification_screen(from_screen="edit_profile")
            else:
                key = self.sanitize_email(old_email)
                self.accounts_ref.child(key).update({"Name": new_name, "Work": new_work, "preferences": new_pref})
                self.current_user.update({"Name": new_name, "Work": new_work, "preferences": new_pref})
                messagebox.showinfo("Saved", "Profile updated.")
                self.show_main_profile_screen()

        ctk.CTkButton(frm, text="Save Changes", command=save_changes, width=ENTRY_W, height=48,
                      font=("Lato", 16, "bold"), fg_color=PRIMARY_COLOR,
                      text_color="#FFFFFF", corner_radius=25).pack()

    def show_settings_screen(self):
        messagebox.showinfo("Settings", "Settings screen will be implemented soon.")

    def show_help_support_screen(self):
        messagebox.showinfo("Help & Support", "Help & Support screen will be implemented soon.")

    def show_go_premium_screen(self):
        self.clear_window()

        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        win_w = 1366
        win_h = 768
        center_x = win_w // 2

        # ---- back arrow ----
        if os.path.exists(BACK_ARROW_ICON_PATH):
            arrow = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
            back_lbl = tk.Label(self.current_window, image=arrow,
                                bg=self.get_gradient_color_at(30), cursor="hand2")
            back_lbl.image = arrow
            back_lbl.place(x=30, y=20)
            back_lbl.bind("<Button-1>", lambda _e: self.show_home_screen())

        # ---- header ----
        tk.Label(self.current_window, text="Go Premium", font=("Lato", 28, "bold"),
                 fg=TEXT_COLOR, bg=self.get_gradient_color_at(110)).place(relx=0.5, y=110, anchor="center")

        tk.Label(self.current_window, text="Unlock all features & enjoy unlimited power",
                 font=("Lato", 14), fg=PLACEHOLDER_COLOR,
                 bg=self.get_gradient_color_at(145)).place(relx=0.5, y=150, anchor="center")

        # ---- perks ----
        perks = [
            ("../Data/UI/open padlock.png", "#F2DAFC", "Unlimited smart assistant usage"),
            ("../Data/UI/block.png", "#FBE5DA", "No ads – 100% distraction‑free"),
            ("../Data/UI/flash.png", "#F5DBE4", "Priority access & fast responses"),
            ("../Data/UI/photo.png", "#D8E5F6", "Image analysis without limits"),
            ("../Data/UI/user.png", "#C8F1CF", "Personalized experience"),
        ]

        row_gap = 56
        icon_d = 38
        start_y = 200

        for i, (icon_path, bg_hex, caption) in enumerate(perks):
            y = start_y + i * row_gap
            text_width_estimate = 300
            row_width = icon_d + 20 + text_width_estimate
            row_left = center_x - row_width // 2
            icon_x = row_left
            text_x = row_left + icon_d + 20

            circ = tk.Canvas(self.current_window, width=icon_d, height=icon_d,
                             bg=self.get_gradient_color_at(y), highlightthickness=0)
            circ.place(x=icon_x, y=y)
            circ.create_oval(0, 0, icon_d, icon_d, fill=bg_hex, outline=bg_hex)
            if os.path.exists(icon_path):
                raw = Image.open(icon_path).resize((20, 20), Image.LANCZOS)
                bmp = ImageTk.PhotoImage(raw)
                circ.image = bmp
                circ.create_image(icon_d // 2, icon_d // 2, image=bmp)

            tk.Label(self.current_window, text=caption, font=("Lato", 15),
                     fg=TEXT_COLOR, bg=self.get_gradient_color_at(y)).place(x=text_x, y=y + 5)

        # ---- plan helper ----
        def rounded_border(canvas, x1, y1, x2, y2, r, col):
            pts = []

            def a(cx, cy, start, end):
                for deg in range(start, end + 1, 30):
                    rad = math.radians(deg)
                    pts.append((cx + r * math.cos(rad), cy + r * math.sin(rad)))

            pts += [(x1 + r, y1), (x2 - r, y1)]
            a(x2 - r, y1 + r, 270, 360)
            pts += [(x2, y1 + r), (x2, y2 - r)]
            a(x2 - r, y2 - r, 0, 90)
            pts += [(x2 - r, y2), (x1 + r, y2)]
            a(x1 + r, y2 - r, 90, 180)
            pts += [(x1, y2 - r), (x1, y1 + r)]
            a(x1 + r, y1 + r, 180, 270)
            canvas.create_polygon(pts, outline=col, width=2, fill="white", smooth=True)

        # ---- plan cards ----
        CARD_W, CARD_H = 560, 110
        card_x = center_x - CARD_W // 2

        def plan_card(top_y, title, price, border_col, recommended=False):
            def on_click(_e, plan=title):
                self.show_payment_screen()

            can = tk.Canvas(self.current_window, width=CARD_W, height=CARD_H,
                            bg=self.get_gradient_color_at(top_y + CARD_H // 2), highlightthickness=0, cursor="hand2")
            can.place(x=card_x, y=top_y)
            rounded_border(can, 1, 1, CARD_W - 1, CARD_H - 1, 24, border_col)
            can.bind("<Button-1>", on_click)

            if recommended:
                badge_w, badge_h = 120, 26
                badge_canvas = tk.Canvas(self.current_window, width=badge_w, height=badge_h,
                                         bg=self.get_gradient_color_at(top_y - 12), highlightthickness=0,
                                         cursor="hand2")
                badge_canvas.place(x=card_x + 30, y=top_y - 12)

                radius = 13
                badge_canvas.create_oval(0, 0, 2 * radius, badge_h, fill="#ec4899", outline="#ec4899")
                badge_canvas.create_oval(badge_w - 2 * radius, 0, badge_w, badge_h, fill="#ec4899", outline="#ec4899")
                badge_canvas.create_rectangle(radius, 0, badge_w - radius, badge_h, fill="#ec4899", outline="#ec4899")
                badge_canvas.create_text(badge_w // 2, badge_h // 2, text="RECOMMENDED",
                                         font=("Lato", 10, "bold"), fill="white")
                badge_canvas.bind("<Button-1>", on_click)

            title_lbl = tk.Label(self.current_window, text=title, font=("Lato", 18, "bold"),
                                 fg=TEXT_COLOR, bg="white", cursor="hand2")
            title_lbl.place(x=card_x + 30, y=top_y + 20)
            title_lbl.bind("<Button-1>", on_click)

            price_lbl = tk.Label(self.current_window, text=price, font=("Lato", 14),
                                 fg=border_col, bg="white", cursor="hand2")
            price_lbl.place(x=card_x + 30, y=top_y + 60)
            price_lbl.bind("<Button-1>", on_click)

        plan_card(490, "Monthly Plan", "$4.99 / month", "#a78bfa")
        plan_card(630, "Yearly Plan", "$49.99 / year", "#ec4899", recommended=True)

    def show_payment_screen(self):
        self.clear_window()

        bg_img = self.draw_background2()
        bg_label = tk.Label(self.current_window, image=bg_img)
        bg_label.image = bg_img
        bg_label.place(relwidth=1, relheight=1)

        # ----- 2. Back Arrow -----
        if os.path.exists(BACK_ARROW_ICON_PATH):
            back_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
            lbl = tk.Label(
                self.current_window,
                image=back_img,
                bg=self.get_gradient_color_at(30),
                cursor="hand2"
            )
            lbl.image = back_img
            lbl.place(x=30, y=20)
            lbl.bind("<Button-1>", lambda e: self.show_go_premium_screen())

        # ----- 3. User Name -----
        user = self.current_user or {}
        Name = user.get("Name", "")

        # ----- 4. Container -----
        container = tk.Frame(self.current_window, bg=self.get_gradient_color_at(200))
        container.place(relx=0.5, rely=0.5, anchor="center")

        # Title
        tk.Label(
            container,
            text="Payment",
            font=("Lato", 24, "bold"),
            bg=container["bg"],
            fg=TEXT_COLOR
        ).pack(pady=(0, 10))

        # Subtitle
        tk.Label(
            container,
            text="Enter your payment details below",
            font=("Lato", 14),
            bg=container["bg"],
            fg=PLACEHOLDER_COLOR
        ).pack(pady=(0, 20))

        # ----- 5. Form -----
        form_frame = tk.Frame(container, bg=container["bg"])
        form_frame.pack()

        entry_w, entry_h, radius = 350, 45, 15

        def make_entry(label, placeholder, is_last=False):
            tk.Label(
                form_frame,
                text=label,
                font=TEXT_FONT,
                fg=TEXT_COLOR,
                bg=form_frame["bg"],
                anchor="w"
            ).pack(fill="x", padx=5)
            entry = ctk.CTkEntry(
                form_frame,
                width=entry_w,
                height=entry_h,
                corner_radius=radius,
                font=("Lato", 12),
                fg_color="#FFFFFF",
                text_color=TEXT_COLOR,
                placeholder_text=placeholder,
                placeholder_text_color=PLACEHOLDER_COLOR
            )
            entry.pack(pady=(5, 20 if not is_last else 10))
            return entry

        name_entry = make_entry("Card Holder Name", f"{Name}")
        card_entry = make_entry("Card Number", "**** **** **** 1234")

        # Expiration Date & Security Code
        row = tk.Frame(form_frame, bg=form_frame["bg"])
        row.pack(pady=(0, 20))

        half_width = (entry_w - 15) // 2

        # Expiration Date column
        col1 = tk.Frame(row, bg=row["bg"])
        col1.pack(side="left", padx=(0, 15))

        tk.Label(
            col1,
            text="Expiration Date",
            font=TEXT_FONT,
            fg=TEXT_COLOR,
            bg=row["bg"],
            anchor="w"
        ).pack(fill="x", padx=5)

        expiry_entry = ctk.CTkEntry(
            col1,
            width=half_width,
            height=entry_h,
            corner_radius=radius,
            font=("Lato", 12),
            fg_color="#FFFFFF",
            text_color=TEXT_COLOR,
            placeholder_text="MM / YY",
            placeholder_text_color=PLACEHOLDER_COLOR
        )
        expiry_entry.pack(pady=(5, 0))

        # Security Code column
        col2 = tk.Frame(row, bg=row["bg"])
        col2.pack(side="left")

        tk.Label(
            col2,
            text="Security Code",
            font=TEXT_FONT,
            fg=TEXT_COLOR,
            bg=row["bg"],
            anchor="w"
        ).pack(fill="x", padx=5)

        cvv_entry = ctk.CTkEntry(
            col2,
            width=half_width,
            height=entry_h,
            corner_radius=radius,
            font=("Lato", 12),
            fg_color="#FFFFFF",
            text_color=TEXT_COLOR,
            placeholder_text="123",
            placeholder_text_color=PLACEHOLDER_COLOR
        )
        cvv_entry.pack(pady=(5, 0))

        # ----- 6. Pay Now Button -----
        def coming_soon():
            messagebox.showinfo("Payment Feature", "The payment feature will be implemented soon.")

        ctk.CTkButton(
            form_frame,
            text="Pay Now",
            width=entry_w,
            height=48,
            font=("Lato", 16, "bold"),
            fg_color=PRIMARY_COLOR,
            text_color="#FFFFFF",
            corner_radius=25,
            command=coming_soon
        ).pack(pady=(0, 10))

    def show_smart_home_screen(self) -> None:
        self.clear_window()
        self.current_window.configure(bg=GRADIENT_COLOR1)

        WIN_W, WIN_H = 1366, 800
        CARD_H = 74
        BTN_SIDE, BTN_RADIUS = 40, 10
        CANVAS_Y = 340
        CANVAS_H = WIN_H - CANVAS_Y

        email = self.current_email
        user_file_path = f"../Data/Smart home/users/{email}.txt"
        os.makedirs(os.path.dirname(user_file_path), exist_ok=True)

        room_map = {
            "bed room": ("../Data/Smart home/bedroom.jpg", "../Data/UI/bed.png"),
            "bath room": ("../Data/Smart home/bathroom.jpg", "../Data/UI/bath-tub.png"),
            "living room": ("../Data/Smart home/livingroom.jpg", "../Data/UI/sofa.png"),
            "kitchen": ("../Data/Smart home/kitchen.jpg", "../Data/UI/spoon-and-fork.png"),
            "front door": ("../Data/Smart home/front door.jpg", "../Data/UI/door.png"),
        }

        if os.path.exists(BACK_ARROW_ICON_PATH):
            back_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
            back_lbl = tk.Label(self.current_window, image=back_img, bg=GRADIENT_COLOR1, cursor="hand2")
            back_lbl.image = back_img  # keep reference!
            back_lbl.place(x=20, y=20)
            back_lbl.bind("<Button-1>", lambda _e: self.show_home_screen())

        tk.Label(self.current_window, text="Smart Home", font=("Lato", 20, "bold"),
                 fg=TEXT_COLOR, bg=GRADIENT_COLOR1).place(relx=0.5, y=35, anchor="center")

        house_path = "../Data/Smart home/home.jpg"
        if os.path.exists(house_path):
            big_w, big_h = 460, 220
            img = Image.open(house_path).resize((big_w, big_h), Image.LANCZOS)
            mask = Image.new("L", (big_w, big_h), 0)
            ImageDraw.Draw(mask).rounded_rectangle((0, 0, big_w, big_h), radius=25, fill=255)
            rounded = Image.new("RGBA", (big_w, big_h))
            rounded.paste(img, (0, 0), mask)
            photo = ImageTk.PhotoImage(rounded)
            hero = tk.Label(self.current_window, image=photo, bg=GRADIENT_COLOR1)
            hero.image = photo
            hero.place(relx=0.5, y=70, anchor="n")

        room_count_label = tk.Label(self.current_window, text="0 rooms", font=("Lato", 13),
                                    fg=PLACEHOLDER_COLOR, bg=GRADIENT_COLOR1)
        room_count_label.place(relx=0.5, y=310, anchor="center")

        scroll_canvas = tk.Canvas(self.current_window, width=WIN_W, height=CANVAS_H,
                                  bg=GRADIENT_COLOR1, highlightthickness=0)
        scroll_canvas.place(x=0, y=CANVAS_Y)

        scrollbar = tk.Scrollbar(self.current_window, orient="vertical", command=scroll_canvas.yview)
        scrollbar.place(x=WIN_W - 18, y=CANVAS_Y, height=CANVAS_H)

        scrollable_frame = tk.Frame(scroll_canvas, bg=GRADIENT_COLOR1, width=WIN_W)
        scroll_canvas.create_window((0, 0), window=scrollable_frame, anchor="nw", width=WIN_W)

        scrollable_frame.bind("<Configure>", lambda e: scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all")))
        scroll_canvas.configure(yscrollcommand=scrollbar.set)

        scroll_canvas.bind_all("<MouseWheel>", lambda e: scroll_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units"))
        scroll_canvas.bind_all("<Button-4>", lambda e: scroll_canvas.yview_scroll(-1, "units"))
        scroll_canvas.bind_all("<Button-5>", lambda e: scroll_canvas.yview_scroll(1, "units"))

        # Helpers to manage file
        def load_rooms():
            if not os.path.exists(user_file_path):
                return []
            with open(user_file_path, "r", encoding="utf-8") as f:
                return [line.strip().split(",", 1) for line in f if line.strip()]

        def save_rooms(room_list):
            with open(user_file_path, "w", encoding="utf-8") as f:
                for name, r_type in room_list:
                    f.write(f"{name},{r_type}\n")

        def update_room_count():
            total = len(scrollable_frame.winfo_children()) - 1  # subtract add button
            room_count_label.config(text=f"{total} room" + ("s" if total != 1 else ""))

        def remove_room(row_widget, name, r_type):
            confirm = tk.messagebox.askyesno(
                "Confirm Deletion",
                f"Are you sure you want to delete the room:\n'{name}'?"
            )
            if not confirm:
                return

            # Remove room from UI
            row_widget.destroy()

            # Remove room from user file
            room_data = load_rooms()
            room_data = [r for r in room_data if not (r[0] == name and r[1] == r_type)]
            save_rooms(room_data)

            # Delete the associated device file
            safe_room = name.replace("/", "_")
            device_file_path = f"../Data/Smart home/users/{email}/{safe_room}.txt"
            if os.path.exists(device_file_path):
                os.remove(device_file_path)

            update_room_count()

        def edit_room(name, r_type, row_widget):
            popup = ctk.CTkToplevel(self.current_window)
            popup.title("Edit Room")
            popup.geometry("400x300+600+300")
            popup.configure(fg_color=BG_COLOR)
            popup.grab_set()

            tk.Label(popup, text="Edit Room", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR).pack(pady=(20, 15))

            name_var = tk.StringVar(value=name)
            name_entry = ctk.CTkEntry(popup, width=300, height=45, font=SUBTITLE_FONT,
                                      fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                      textvariable=name_var, corner_radius=15)
            name_entry.pack(pady=(0, 15))

            type_var = tk.StringVar(value=r_type)
            type_dropdown = ctk.CTkComboBox(popup, values=list(room_map.keys()),
                                            variable=type_var, width=300, height=45,
                                            font=SUBTITLE_FONT, corner_radius=15,
                                            fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                            dropdown_fg_color=BG_COLOR, dropdown_text_color=TEXT_COLOR,
                                            dropdown_hover_color=PRIMARY_COLOR,
                                            button_color=PRIMARY_COLOR, button_hover_color=PRIMARY_COLOR)
            type_dropdown.pack(pady=(0, 25))

            def submit_edit():
                new_name = name_var.get().strip()
                new_type = type_var.get().strip()
                if not new_name or new_type not in room_map:
                    tk.messagebox.showerror("Invalid Input", "Please enter a name and select a valid type.")
                    return

                # Update file
                room_data = load_rooms()
                for i, (n, t) in enumerate(room_data):
                    if n == name and t == r_type:
                        room_data[i] = (new_name, new_type)
                        break
                save_rooms(room_data)

                # Refresh UI
                row_widget.destroy()
                img_path, icon_path = room_map[new_type]
                room_card(scrollable_frame, img_path, icon_path, new_name).pack(before=add_row, fill="x", pady=8)
                update_room_count()
                popup.destroy()

            ctk.CTkButton(popup, text="Update", width=200, height=45, font=("Lato", 14, "bold"),
                          fg_color=PRIMARY_COLOR, corner_radius=25, text_color="#FFFFFF",
                          command=submit_edit).pack()

        def room_card(container, img_path, icon_path, name, r_type=None):
            CARD_W = 580
            row = tk.Frame(container, bg=GRADIENT_COLOR1, height=CARD_H)
            row.pack(fill="x", pady=8)
            row.pack_propagate(False)

            frame = tk.Frame(row, width=CARD_W, height=CARD_H, bg=GRADIENT_COLOR1)
            frame.pack(anchor="center")

            cv = tk.Canvas(frame, width=CARD_W, height=CARD_H,
                           bg=GRADIENT_COLOR1, highlightthickness=0)
            cv.place(x=0, y=0)
            self.draw_rounded_rectangle(cv, 0, 0, CARD_W, CARD_H, 20, "#ffffff")

            if os.path.exists(img_path):
                img = Image.open(img_path).resize((50, 50), Image.LANCZOS)
                mask = Image.new("L", (50, 50), 0)
                ImageDraw.Draw(mask).rounded_rectangle((0, 0, 50, 50), radius=10, fill=255)
                rounded = Image.new("RGBA", (50, 50))
                rounded.paste(img, (0, 0), mask)
                p = ImageTk.PhotoImage(rounded)
                lbl = tk.Label(frame, image=p, bg="#ffffff")
                lbl.image = p
                lbl.place(x=16, y=12)

            if os.path.exists(icon_path):
                icon = ImageTk.PhotoImage(Image.open(icon_path).resize((20, 20), Image.LANCZOS))
                lbl = tk.Label(frame, image=icon, bg="#ffffff")
                lbl.image = icon
                lbl.place(x=80, y=26)

            tk.Label(frame, text=name, font=("Lato", 13, "bold"), fg="#000000", bg="#ffffff").place(x=110, y=25)

            # Edit icon
            if os.path.exists("../Data/UI/pen 1.png"):
                edit_img = ImageTk.PhotoImage(Image.open("../Data/UI/pen 1.png").resize((18, 18), Image.LANCZOS))
                edit_btn = tk.Label(frame, image=edit_img, bg="#ffffff", cursor="hand2")
                edit_btn.image = edit_img
                edit_btn.place(x=CARD_W - 75, y=28)
                edit_btn.bind("<Button-1>", lambda e: edit_room(name, r_type, row))

            # Delete icon
            if os.path.exists("../Data/UI/bin.png"):
                del_img = ImageTk.PhotoImage(Image.open("../Data/UI/bin.png").resize((18, 18), Image.LANCZOS))
                del_btn = tk.Label(frame, image=del_img, bg="#ffffff", cursor="hand2")
                del_btn.image = del_img
                del_btn.place(x=CARD_W - 35, y=28)
                del_btn.bind("<Button-1>", lambda e: remove_room(row, name, r_type))

            # Bind frame and children to open smart devices screen
            def open_devices_screen(_e):
                self.show_smart_devices_screen(name, r_type)

            # Avoid binding edit/delete buttons
            for widget in frame.winfo_children():
                if isinstance(widget, tk.Label) and getattr(widget, 'image', None) in [edit_img, del_img]:
                    continue
                widget.bind("<Button-1>", open_devices_screen)

            frame.bind("<Button-1>", open_devices_screen)

            return row

        # Add button row
        add_row = tk.Frame(scrollable_frame, bg=GRADIENT_COLOR1, height=CARD_H)
        add_row.pack(fill="x", pady=8)
        add_row.pack_propagate(False)

        if os.path.exists("../Data/UI/add.png"):
            plus_p = ImageTk.PhotoImage(Image.open("../Data/UI/add.png").resize((20, 20), Image.LANCZOS))
            c = tk.Canvas(add_row, width=BTN_SIDE, height=BTN_SIDE, bg=GRADIENT_COLOR1, highlightthickness=0)
            c.place(relx=0.668, rely=1.0, x=20, y=-((CARD_H - BTN_SIDE) // 2), anchor="sw")

            def draw_rounded_square(can, x1, y1, x2, y2, r, col):
                can.create_arc(x1, y1, x1 + 2 * r, y1 + 2 * r, start=90, extent=90, fill=col, outline=col)
                can.create_arc(x2 - 2 * r, y1, x2, y1 + 2 * r, start=0, extent=90, fill=col, outline=col)
                can.create_arc(x2 - 2 * r, y2 - 2 * r, x2, y2, start=270, extent=90, fill=col, outline=col)
                can.create_arc(x1, y2 - 2 * r, x1 + 2 * r, y2, start=180, extent=90, fill=col, outline=col)
                can.create_rectangle(x1 + r, y1, x2 - r, y2, fill=col, outline=col)
                can.create_rectangle(x1, y1 + r, x2, y2 - r, fill=col, outline=col)

            draw_rounded_square(c, 0, 0, BTN_SIDE, BTN_SIDE, BTN_RADIUS, PRIMARY_COLOR)
            c.create_image(BTN_SIDE // 2, BTN_SIDE // 2, image=plus_p)
            c.image = plus_p
            c.configure(cursor="hand2")

            def open_add_room_dialog():
                popup = ctk.CTkToplevel(self.current_window)
                popup.title("Add Room")
                popup.geometry("400x300+600+300")
                popup.configure(fg_color=BG_COLOR)
                popup.grab_set()

                tk.Label(popup, text="Add Room", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR).pack(pady=(20, 15))

                name_entry = ctk.CTkEntry(popup, width=300, height=45, font=SUBTITLE_FONT, corner_radius=15,
                                          fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                          placeholder_text="Room Name", placeholder_text_color=PLACEHOLDER_COLOR)
                name_entry.pack(pady=(0, 15))

                type_var = tk.StringVar()
                type_dropdown = ctk.CTkComboBox(
                    popup, values=list(room_map.keys()), variable=type_var, width=300, height=45, font=SUBTITLE_FONT,
                    corner_radius=15, fg_color=BG_COLOR, text_color=TEXT_COLOR,
                    dropdown_fg_color=BG_COLOR, dropdown_text_color=TEXT_COLOR,
                    dropdown_hover_color=PRIMARY_COLOR,
                    button_color=PRIMARY_COLOR, button_hover_color=PRIMARY_COLOR)
                type_dropdown.set("Select Type")
                type_dropdown.pack(pady=(0, 25))

                def submit():
                    name = name_entry.get().strip()
                    r_type = type_var.get().strip()

                    if not name or r_type not in room_map:
                        tk.messagebox.showerror("Invalid Input", "Please enter a name and choose a room type.")
                        return

                    with open(user_file_path, "a", encoding="utf-8") as f:
                        f.write(f"{name},{r_type}\n")

                    img_path, icon_path = room_map[r_type]
                    room_card(scrollable_frame, img_path, icon_path, name, r_type).pack(before=add_row, fill="x",
                                                                                        pady=8)
                    update_room_count()
                    popup.destroy()

                add_btn = ctk.CTkButton(popup, text="ADD", width=200, height=45, font=("Lato", 14, "bold"),
                                        fg_color=PRIMARY_COLOR, corner_radius=25, text_color="#FFFFFF",
                                        command=submit)
                add_btn.pack()

            c.bind("<Button-1>", lambda _e: open_add_room_dialog())

        # Load saved rooms
        for name, r_type in load_rooms():
            if r_type in room_map:
                img_path, icon_path = room_map[r_type]
                room_card(scrollable_frame, img_path, icon_path, name, r_type).pack(before=add_row, fill="x", pady=8)

        update_room_count()

    def show_smart_devices_screen(self, room_name: str, room_type: str) -> None:
        self.clear_window()
        self.current_window.configure(bg=GRADIENT_COLOR1)

        WIN_W, WIN_H = 1366, 800
        CARD_H = 74
        BTN_SIDE, BTN_RADIUS = 40, 10
        CANVAS_Y = 340
        CANVAS_H = WIN_H - CANVAS_Y

        email = self.current_email
        safe_room = room_name.replace("/", "_")
        device_file = f"../Data/Smart home/users/{email}/{safe_room}.txt"
        os.makedirs(os.path.dirname(device_file), exist_ok=True)

        room_map = {
            "bed room": ("../Data/Smart home/bedroom.jpg", "../Data/UI/bed.png"),
            "bath room": ("../Data/Smart home/bathroom.jpg", "../Data/UI/bath-tub.png"),
            "living room": ("../Data/Smart home/livingroom.jpg", "../Data/UI/sofa.png"),
            "kitchen": ("../Data/Smart home/kitchen.jpg", "../Data/UI/spoon-and-fork.png"),
            "front door": ("../Data/Smart home/front door.jpg", "../Data/UI/door.png"),
        }

        device_icon_map = {
            "light": "../Data/UI/light.png",
            "fan": "../Data/UI/fan.png",
            "camera": "../Data/UI/cmaera.png",
            "heat sensor": "../Data/UI/heat.png",
            "smart door": "../Data/UI/door.png",
            "motion sensor": "../Data/UI/motion-sensor.png"
        }

        if os.path.exists(BACK_ARROW_ICON_PATH):
            back_img = ImageTk.PhotoImage(Image.open(BACK_ARROW_ICON_PATH).resize((25, 25)))
            back_lbl = tk.Label(self.current_window, image=back_img, bg=GRADIENT_COLOR1, cursor="hand2")
            back_lbl.image = back_img
            back_lbl.place(x=20, y=20)
            back_lbl.bind("<Button-1>", lambda _e: self.show_smart_home_screen())

        tk.Label(self.current_window, text=room_name, font=("Lato", 20, "bold"),
                 fg=TEXT_COLOR, bg=GRADIENT_COLOR1).place(relx=0.5, y=35, anchor="center")

        hero_path = room_map.get(room_type, (None,))[0]
        if hero_path and os.path.exists(hero_path):
            big_w, big_h = 460, 220
            img = Image.open(hero_path).resize((big_w, big_h), Image.LANCZOS)
            mask = Image.new("L", (big_w, big_h), 0)
            ImageDraw.Draw(mask).rounded_rectangle((0, 0, big_w, big_h), radius=25, fill=255)
            rounded = Image.new("RGBA", (big_w, big_h))
            rounded.paste(img, (0, 0), mask)
            photo = ImageTk.PhotoImage(rounded)
            hero_lbl = tk.Label(self.current_window, image=photo, bg=GRADIENT_COLOR1)
            hero_lbl.image = photo
            hero_lbl.place(relx=0.5, y=70, anchor="n")

        device_count_lbl = tk.Label(self.current_window, text="0 devices", font=("Lato", 13),
                                    fg=PLACEHOLDER_COLOR, bg=GRADIENT_COLOR1)
        device_count_lbl.place(relx=0.5, y=310, anchor="center")

        canvas = tk.Canvas(self.current_window, width=WIN_W, height=CANVAS_H,
                           bg=GRADIENT_COLOR1, highlightthickness=0)
        canvas.place(x=0, y=CANVAS_Y)

        scrollbar = tk.Scrollbar(self.current_window, orient="vertical", command=canvas.yview)
        scrollbar.place(x=WIN_W - 18, y=CANVAS_Y, height=CANVAS_H)

        frame_devices = tk.Frame(canvas, bg=GRADIENT_COLOR1, width=WIN_W)
        canvas.create_window((0, 0), window=frame_devices, anchor="nw", width=WIN_W)

        frame_devices.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.configure(yscrollcommand=scrollbar.set)
        canvas.bind_all("<MouseWheel>", lambda e: canvas.yview_scroll(int(-1 * (e.delta / 120)), "units"))

        def load_devices():
            if not os.path.exists(device_file):
                return []
            with open(device_file, "r", encoding="utf-8") as f:
                return [line.strip().split(",", 1) for line in f if line.strip()]

        def save_devices(dev_list):
            with open(device_file, "w", encoding="utf-8") as f:
                for n, t in dev_list:
                    f.write(f"{n},{t}\n")

        def refresh_count():
            total = len(frame_devices.winfo_children()) - 1
            device_count_lbl.config(text=f"{total} device" + ("s" if total != 1 else ""))

        def delete_device(row, name, d_type):
            if not tk.messagebox.askyesno("Confirm Deletion", f"Delete device '{name}'?"):
                return
            row.destroy()
            data = [d for d in load_devices() if not (d[0] == name and d[1] == d_type)]
            save_devices(data)
            refresh_count()

        def toggle_device(device_name, device_type, state):
            # Skip if Arduino is not ready
            if not arduino or not arduino.is_open:
                print("Arduino not connected.")
                return

            # Handle bathroom light logic
            if (room_type.lower() == "bath room" and
                    room_name.lower() == "bathroom" and
                    device_name.lower() == "bathroom light" and
                    device_type.lower() == "light"):

                cmd = "turn on John" if state else "turn off John"

            elif (room_type.lower() == "bed room" and
                    room_name.lower() == "bedroom" and
                    device_name.lower() == "bedroom light" and
                    device_type.lower() == "light"):
                cmd = "turn on" if state else "turn off"

            else:
                print(f"{device_name} switched {'on' if state else 'off'}")
                return

            # Send the command via your send_command method
            response = self.send_command(cmd)
            print(response)

        def add_device_card(dev_name, dev_type):
            CARD_W = 580
            row = tk.Frame(frame_devices, bg=GRADIENT_COLOR1, height=CARD_H)
            row.pack(fill="x", pady=8)
            row.pack_propagate(False)

            frame = tk.Frame(row, width=CARD_W, height=CARD_H, bg=GRADIENT_COLOR1)
            frame.pack(anchor="center")

            cv = tk.Canvas(frame, width=CARD_W, height=CARD_H,
                           bg=GRADIENT_COLOR1, highlightthickness=0)
            cv.place(x=0, y=0)
            self.draw_rounded_rectangle(cv, 0, 0, CARD_W, CARD_H, 20, "#ffffff")

            icon_path = device_icon_map.get(dev_type)
            if icon_path and os.path.exists(icon_path):
                icon_img = ImageTk.PhotoImage(Image.open(icon_path).resize((26, 26), Image.LANCZOS))
                lbl_icon = tk.Label(frame, image=icon_img, bg="#fff")
                lbl_icon.image = icon_img
                lbl_icon.place(x=30, y=24)

            tk.Label(frame, text=dev_name, font=("Lato", 13, "bold"), fg="#000", bg="#fff").place(x=80, y=25)

            if dev_type in ["light", "fan", "smart door"]:
                switch = ctk.CTkSwitch(
                    frame,
                    text="",
                    command=lambda: toggle_device(dev_name, dev_type, switch.get()),
                    fg_color="#e0e0e0",
                    progress_color="#6a4dfc",
                    bg_color="#ffffff",
                    width=60,
                    height=28
                )
                switch.place(x=CARD_W - 100, y=22)

            # Delete button
            if os.path.exists("../Data/UI/bin.png"):
                bin_img = ImageTk.PhotoImage(Image.open("../Data/UI/bin.png").resize((18, 18), Image.LANCZOS))
                b = tk.Label(frame, image=bin_img, bg="#fff", cursor="hand2")
                b.image = bin_img
                b.place(x=CARD_W - 35, y=28)
                b.bind("<Button-1>", lambda e: delete_device(row, dev_name, dev_type))

        for n, t in load_devices():
            if t in device_icon_map:
                add_device_card(n, t)

        add_row = tk.Frame(frame_devices, bg=GRADIENT_COLOR1, height=CARD_H)
        add_row.pack(fill="x", pady=8)
        add_row.pack_propagate(False)

        if os.path.exists("../Data/UI/add.png"):
            plus_img = ImageTk.PhotoImage(Image.open("../Data/UI/add.png").resize((20, 20), Image.LANCZOS))
            c = tk.Canvas(add_row, width=BTN_SIDE, height=BTN_SIDE, bg=GRADIENT_COLOR1, highlightthickness=0)
            c.place(relx=0.668, rely=1.0, x=20, y=-((CARD_H - BTN_SIDE) // 2), anchor="sw")

            def draw_sq(can, x1, y1, x2, y2, r, col):
                can.create_arc(x1, y1, x1 + 2 * r, y1 + 2 * r, start=90, extent=90, fill=col, outline=col)
                can.create_arc(x2 - 2 * r, y1, x2, y1 + 2 * r, start=0, extent=90, fill=col, outline=col)
                can.create_arc(x2 - 2 * r, y2 - 2 * r, x2, y2, start=270, extent=90, fill=col, outline=col)
                can.create_arc(x1, y2 - 2 * r, x1 + 2 * r, y2, start=180, extent=90, fill=col, outline=col)
                can.create_rectangle(x1 + r, y1, x2 - r, y2, fill=col, outline=col)
                can.create_rectangle(x1, y1 + r, x2, y2 - r, fill=col, outline=col)

            draw_sq(c, 0, 0, BTN_SIDE, BTN_SIDE, BTN_RADIUS, PRIMARY_COLOR)
            c.create_image(BTN_SIDE // 2, BTN_SIDE // 2, image=plus_img)
            c.image = plus_img
            c.configure(cursor="hand2")

            def open_add_device_dialog():
                pop = ctk.CTkToplevel(self.current_window)
                pop.title("Add Device")
                pop.geometry("400x300+600+300")
                pop.configure(fg_color=BG_COLOR)
                pop.grab_set()

                tk.Label(pop, text="Add Device", font=TITLE_FONT, bg=BG_COLOR, fg=TEXT_COLOR).pack(pady=(20, 15))

                name_entry = ctk.CTkEntry(pop, width=300, height=45, font=SUBTITLE_FONT, corner_radius=15,
                                          fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                          placeholder_text="Device Name", placeholder_text_color=PLACEHOLDER_COLOR)
                name_entry.pack(pady=(0, 15))

                type_var = tk.StringVar()
                ctk.CTkComboBox(pop, values=list(device_icon_map.keys()), variable=type_var, width=300, height=45,
                                font=SUBTITLE_FONT, corner_radius=15, fg_color=BG_COLOR, text_color=TEXT_COLOR,
                                button_color=PRIMARY_COLOR, dropdown_fg_color=BG_COLOR,
                                dropdown_text_color=TEXT_COLOR, dropdown_hover_color=PRIMARY_COLOR).pack(pady=(0, 25))

                def submit():
                    d_name = name_entry.get().strip()
                    d_type = type_var.get().strip()
                    if not d_name or d_type not in device_icon_map:
                        tk.messagebox.showerror("Invalid", "Enter a name and select a valid device type.")
                        return
                    with open(device_file, "a", encoding="utf-8") as f:
                        f.write(f"{d_name},{d_type}\n")
                    add_device_card(d_name, d_type)
                    refresh_count()
                    pop.destroy()

                ctk.CTkButton(pop, text="ADD", width=200, height=45, font=("Lato", 14, "bold"),
                              fg_color=PRIMARY_COLOR, corner_radius=25, text_color="#FFF",
                              command=submit).pack()

            c.bind("<Button-1>", lambda _e: open_add_device_dialog())

        refresh_count()

if __name__ == "__main__":
    AstraApp()